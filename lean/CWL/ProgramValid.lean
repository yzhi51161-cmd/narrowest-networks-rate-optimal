import CWL.ProgramBase
import CWL.SliceSemantics

/-! ProgramLinks -/

/-! A geographically contiguous sequence of real input seed edges produces
an honest contiguous program of masked segments between the two actual
updated states. This applies to zero gate values and collapsed seed edges. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n L : ℕ}

theorem pair_path {A Q B : Type*} (fa fb : Q→B) (v : A→B) (mk : A×A→Q) (p : A) (xs : List A)
    (h : ∀ ab ∈ seedPairs (p::xs), fa (mk ab)=v ab.1 ∧ fb (mk ab)=v ab.2) :
    Connects fa fb (v p) (v ((p::xs).getLastD p)) ((seedPairs (p::xs)).map mk) := by
  induction xs generalizing p with
  | nil => rfl
  | cons q xs ih =>
    have he := h (p,q) (by simp [seedPairs])
    have ht := ih q (fun ab hab => h ab (by simp [seedPairs,hab]))
    change v p=fa (mk (p,q)) ∧ _
    refine ⟨he.1.symm,?_⟩
    rw [he.2]; simpa [List.getLastD_cons] using ht

theorem seedPath_ends (old : Fin m→PWire σ) (rows : Fin 2→PRow σ) (ep : Fin 2→HomPoint σ)
    (u : σ→ℝ) (e : SeedEdge m) :
    ∃ t, seedPath old rows ep u e=e.a::t ∧ (e.a::t).getLastD e.a=e.b := by
  classical unfold seedPath
  split <;> first | (split <;> first | (split <;> exact ⟨_,rfl,rfl⟩) | exact ⟨_,rfl,rfl⟩) |
    exact ⟨_,rfl,rfl⟩

theorem true_pair_masked {old : Fin m→PWire σ} {rows : Fin 2→PRow σ} {ep : Fin 2→HomPoint σ}
    {u : σ→ℝ} (e : SeedEdge m) (p q : SeedID m) (ha : seedOn old rows ep u e e.a)
    (hb : seedOn old rows ep u e e.b) (hpq : (p,q)∈seedPairs (seedPath old rows ep u e))
    (hp : seedValid old rows ep u p) (hq : seedValid old rows ep u q) (j : Fin 2) :
    let M := seedMask old rows ep u p q
    (gateImage rows (seedAt old rows ep p) M).value u j=max (endpointGate old rows ep u p j) 0 ∧
    (gateImage rows (seedAt old rows ep q) M).value u j=max (endpointGate old rows ep u q j) 0 := by
  classical
  by_cases hn : seedValue old rows ep u e.a ≠ seedValue old rows ep u e.b
  · exact seedPair_gateImage_endpoint e p q ha hb hn hpq hp hq j
  · have eq := not_not.mp hn
    have eg (j : Fin 2) : endpointGate old rows ep u e.a j=endpointGate old rows ep u e.b j := by
      exact congrArg ((rows j).apply u) eq
    have ns (j : Fin 2) : ¬strictCross old rows ep u e j := by
      unfold strictCross; rw [eg]; intro h; rcases h with h|h <;> linarith [h.1,h.2]
    simp only [seedPath,if_neg (ns 0),if_neg (ns 1),seedPairs,List.mem_singleton,Prod.mk.injEq] at hpq
    obtain ⟨hpa,hqb⟩ := hpq
    dsimp only
    rw [gateImage_correct u rows _ hp,gateImage_correct u rows _ hq]
    change (if seedMask old rows ep u p q j then endpointGate old rows ep u p j else 0)=_ ∧
       (if seedMask old rows ep u p q j then endpointGate old rows ep u q j else 0)=_
    have ej : endpointGate old rows ep u p j=endpointGate old rows ep u q j := by rw [hpa,hqb,eg j]
    simp only [seedMask,decide_eq_true_eq,ej,or_self]
    by_cases h : 0<endpointGate old rows ep u q j
    · simp [h,max_eq_left h.le]
    · simp [h,max_eq_right (le_of_not_gt h)]

theorem connects_flatMap {A B X Y : Type*} (fa fb : A→X) (qa qb : B→Y)
    (f : X→Y) (g : A→List B) (s : List A) {x y : X}
    (h : Connects fa fb x y s)
    (each : ∀ e ∈ s, Connects qa qb (f (fa e)) (f (fb e)) (g e)) :
    Connects qa qb (f x) (f y) (s.flatMap g) := by
  induction s generalizing x with
  | nil => exact congrArg f h
  | cons e s ih =>
    rw [List.flatMap_cons]
    apply (connects_append ..).2
    refine ⟨f (fb e),?_,ih h.2 (fun q hq => each q (by simp [hq]))⟩
    rw [h.1]; exact each e (by simp)

theorem links_of_connects (P : SiteMap σ m n) (u : σ→ℝ) (x y : V 2) (s : List (TaggedEdge m n)) :
    Connects (fun e : TaggedEdge m n => vertex P u e.a) (fun e => vertex P u e.b) x y s ↔
      Links P u x y s := by
  induction s generalizing x with
  | nil => rfl
  | cons z s ih => exact and_congr_right fun _ => ih _

def maskedVertex {L} (w : Coord 2 L→ℝ) (d : ℕ) (E : EndpointMask L) (p : SeedID (2*d+1)) :=
  weightedRelu w d (seedValue (globalWire L d) (globalRows L d) (globalEnds E d) w p)

theorem one_seed_links {L d : ℕ} {E : EndpointMask L} {w : Coord 2 L→ℝ} {s : NextSeed (2*d+1)}
    (ok : SeedReady (globalWire L d) (globalRows L d) (globalEnds E d) w s) :
    let old := globalWire L d
    let rows := globalRows L d
    let ep := globalEnds E d
    let P := HistAt old (globalWire L (d+1)) rows ep
    let tags := (incomingSeedTags old rows ep w s.asEdge).map IncomingSeedTag.asTag
    Connects (fun q : TaggedEdge (2*d+1) (2*d+3) => vertex P w q.a) (fun q => vertex P w q.b)
      (maskedVertex w d E s.asEdge.a) (maskedVertex w d E s.asEdge.b) tags := by
  intro old rows ep P tags
  let e := s.asEdge
  obtain ⟨vA,vB,cA,cB⟩ := seed_valid_pair ok
  let knots := seedPath old rows ep w e
  have valid := seedPath_valid e vA vB cA cB
  let fa := fun q : TaggedEdge (2*d+1) (2*d+3) => vertex P w q.a
  let fb := fun q : TaggedEdge (2*d+1) (2*d+3) => vertex P w q.b
  let mk := fun ab => (makeSeedTag old rows ep w e ab).asTag
  have hpair (ab) (hab : ab∈seedPairs knots) :
      fa (mk ab) = maskedVertex w d E ab.1 ∧ fb (mk ab)=maskedVertex w d E ab.2 := by
    obtain ⟨a,b⟩ := ab
    obtain ⟨ha,hb⟩ := seedPairs_mem hab
    have hp := true_pair_masked e a b cA cB hab (valid a ha) (valid b hb)
    have ht (p : SeedID (2*d+1)) (j : Fin 2) :
        maskedVertex w d E p j = max (endpointGate old rows ep w p j) 0 := by
      simp only [maskedVertex,weightedRelu,coordAct,scalarAct,zero_mul,endpointGate,
        global_row_correct,old,rows,ep]
    constructor
    · funext j; rw [ht]; exact (hp j).1
    · funext j; rw [ht]; exact (hp j).2
  obtain ⟨ts,hpath,hlast⟩ := seedPath_ends old rows ep w e
  change knots=e.a::ts at hpath
  rw [hpath] at hpair
  have h := pair_path fa fb (maskedVertex w d E) mk e.a ts hpair
  rw [hlast] at h
  change Connects fa fb _ _ (List.map IncomingSeedTag.asTag (List.map (makeSeedTag old rows ep w e) (seedPairs knots)))
  rw [List.map_map,hpath]
  exact h

theorem physical_program_links {L d : ℕ} {w : Coord 2 L→ℝ} {E : EndpointMask L}
    {seeds : List (NextSeed (2*d+1))} (oldConnected : Connects NextSeed.first NextSeed.last
       (.inl 0) (.inl 1) seeds)
    (valid : ∀ e∈seeds, SeedReady (globalWire L d) (globalRows L d) (globalEnds E d) w e) :
    let ep := globalEnds E d
    let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) ep
    Links P w (weightedRelu w d ((ep 0).value w)) (weightedRelu w d ((ep 1).value w))
      (programInput L d E w seeds) := by
  intro ep P
  let val := fun c : CornerID (2*d+1) => weightedRelu w d ((cornerValue (globalWire L d) ep c).value w)
  let fa := fun q : TaggedEdge (2*d+1) (2*d+3) => vertex P w q.a
  let fb := fun q : TaggedEdge (2*d+1) (2*d+3) => vertex P w q.b
  let g := fun e : NextSeed (2*d+1) => (incomingSeedTags (globalWire L d) (globalRows L d) ep w e.asEdge).map IncomingSeedTag.asTag
  apply (links_of_connects ..).mp
  apply connects_flatMap NextSeed.first NextSeed.last fa fb val g _ oldConnected
  intro e he
  have h := one_seed_links (valid e he)
  simpa only [maskedVertex,NextSeed.asEdge,seedValue,seedAt_asSeed] using h

#print axioms physical_program_links
end CWL.Geometry

/-! ProgramHistory -/

/-! Validity of the canonical stage program for an actual weight array.
The only endpoint distinctness condition is automatic for the tilted
targets and small-error networks. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {L : ℕ}

theorem different_layer_endpoints (w : Coord 2 L→ℝ) (sep : scalarTwo w 0 ≠ scalarTwo w 1)
    (d : ℕ) (hd : d≤L) :
    ((globalEnds (endpointMask w) d 0).value w) ≠ ((globalEnds (endpointMask w) d 1).value w) := by
  rw [history_endpoint_value w d hd,history_endpoint_value w d hd]
  simp only [Fin.val_zero,Nat.cast_zero,Fin.val_one,Nat.cast_one]
  intro h
  have from_d : ∀ k : ℕ, run 0 (weights w) (inputTwo 0) (d+k)=run 0 (weights w) (inputTwo 1) (d+k) := by
    intro k; induction k with
    | zero => exact h
    | succ k ih => exact congrArg (fun z => coordAct 0 (affineStep (weights w (d+k)) z)) ih
  have hL := from_d (L-d)
  rw [Nat.add_sub_of_le hd] at hL
  apply sep; exact congrArg (fun y => affineStep (weights w L) y 0) hL

theorem init_connected :
    Connects NextSeed.first NextSeed.last (.inl 0 : CornerID 1) (.inl 1) [initSeed] :=
  ⟨rfl,rfl⟩

/-- Stage validity is derived inductively from the true gate-image
semantics and continuity; it is not assumed as a separate geometry axiom. -/
theorem actual_program_invariants (w : Coord 2 L→ℝ) (sep : scalarTwo w 0 ≠ scalarTwo w 1)
    (d : ℕ) (hd : d≤L) :
    SeedValidity w d ∧ Connects NextSeed.first NextSeed.last (.inl 0) (.inl 1) (layerSeeds w d) := by
  induction d with
  | zero => exact ⟨init_valid w,init_connected⟩
  | succ d ih =>
    have hd' : d<L := hd
    obtain ⟨ok,connected⟩ := ih (by omega)
    let E := endpointMask w
    let prog := programInput L d E w (layerSeeds w d)
    let st := programStack L d E w (layerSeeds w d)
    let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds E d)
    have link := physical_program_links connected ok
    dsimp only at link
    rw [weighted_relu_endpoint w d hd' 0,weighted_relu_endpoint w d hd' 1] at link
    have trueLinks : Links P w ((globalEnds E (d+1) 0).value w) ((globalEnds E (d+1) 1).value w) prog := link
    have inputReady := program_input_ready L d E w (layerSeeds w d) ok
    have valid := full_stage_seed_ready (globalRows L (d+1)) prog inputReady trueLinks (by intro j; simp [globalEnds])
    have finalLinks : Links P w ((globalEnds E (d+1) 0).value w) ((globalEnds E (d+1) 1).value w) st :=
      replay_links [] prog (mid:=((globalEnds E (d+1) 0).value w)) (by rfl) trueLinks
    have nonempty := links_nonempty finalLinks (different_layer_endpoints w sep (d+1) hd)
    refine ⟨valid,?_⟩
    change Connects _ _ _ _ (seedLayout (globalWire L (d+1)) w st)
    cases eqst : st with
    | nil => exact (nonempty eqst).elim
    | cons e rest => exact seedLayout_connects _ _ _ _

/-- Uniform reconstruction of all edge and cell tables for the true
rectangular network, up to and including the last hidden layer. -/
theorem actual_history_program {u v : Coord 2 L→ℝ}
    (hu : scalarTwo u 0 ≠ scalarTwo u 1) (hv : scalarTwo v 0 ≠ scalarTwo v 1)
    (hist : historyCode u=historyCode v) :
    (∀ d ≤ L, layerSeeds u d=layerSeeds v d) ∧ (∀ d<L, cellTable u d=cellTable v d) :=
  program_history_identifies hist (fun d hd => (actual_program_invariants u hu d hd.le).1)
    (fun d hd => (actual_program_invariants v hv d hd.le).1)

#print axioms actual_program_invariants
#print axioms actual_history_program
end CWL.Geometry
