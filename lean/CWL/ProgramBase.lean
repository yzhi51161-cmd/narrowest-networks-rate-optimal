import CWL.ActualCatalogue
import CWL.CutGeometry
import CWL.LayoutReady

/-! SeedChain -/

/-! Every nonempty retained tag list yields a path of canonical seed
IDs from endpoint zero to endpoint one. The adjacency assertion here
is literal equality of indices, not only equality after evaluation. -/
noncomputable section
namespace CWL.Geometry
variable {σ : Type*} {m n : ℕ}

def Connects {A B : Type*} (a b : A→B) (start finish : B) : List A → Prop
  | [] => start=finish
  | x::xs => start=a x ∧ Connects a b (b x) finish xs

theorem connects_append {A B : Type*} {a b : A→B} {x y : B} (s t : List A) :
    Connects a b x y (s++t) ↔ ∃ z, Connects a b x z s ∧ Connects a b z y t := by
  induction s generalizing x with
  | nil => simp [Connects]
  | cons q s ih =>
    simp only [List.cons_append,Connects,ih]
    constructor
    · rintro ⟨h,z,h₁,h₂⟩; exact ⟨z,⟨h,h₁⟩,h₂⟩
    · rintro ⟨z,⟨h,h₁⟩,h₂⟩; exact ⟨h,z,h₁,h₂⟩

def emitUntil (W : Fin n→PWire σ) (w : σ→ℝ) (t : ℕ→TaggedEdge m n) (k count : ℕ) :
    List (NextSeed n) := by
  classical
  exact ((List.range count).filter (fun i => decide (i=k ∨ turnAt W w t i))).map (seedOfRun W w t k)

open scoped Classical in
theorem emit_succ (W : Fin n→PWire σ) (w : σ→ℝ) (t : ℕ→TaggedEdge m n) (k r : ℕ) :
    emitUntil W w t k (r+1) = emitUntil W w t k r ++
      if r=k ∨ turnAt W w t r then [seedOfRun W w t k r] else [] := by
  classical
  by_cases h : r=k ∨ turnAt W w t r
  · simp [emitUntil,List.range_succ,List.filter_append,h]
  · simp [emitUntil,List.range_succ,List.filter_append,h]

theorem connects_prefix (W : Fin n→PWire σ) (w : σ→ℝ) (t : ℕ→TaggedEdge m n) (k : ℕ) :
    ∀ i ≤ k, Connects NextSeed.first NextSeed.last (.inl 0) (leftCorner t (runHead W w t i))
      (emitUntil W w t k i) := by
  classical
  intro i; induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro h; have hne : i≠k := by omega
    rw [emit_succ]
    by_cases e : turnAt W w t i
    · rw [if_pos (Or.inr e),runHead,if_pos e]
      apply (connects_append ..).2
      refine ⟨_,ih (by omega),rfl,?_⟩
      simp only [Connects,seedOfRun,rightCorner,if_neg hne,leftCorner]
    · rw [if_neg (not_or.mpr ⟨hne,e⟩),List.append_nil,runHead,if_neg e]
      exact ih (by omega)

theorem seedLayout_connects (W : Fin n→PWire σ) (w : σ→ℝ) (e : TaggedEdge m n)
    (s : List (TaggedEdge m n)) :
    Connects NextSeed.first NextSeed.last (.inl 0) (.inl 1) (seedLayout W w (e::s)) := by
  let t := fun j => (e::s).getD j e
  change Connects _ _ _ _ (emitUntil W w t s.length (s.length+1))
  rw [emit_succ,if_pos (Or.inl rfl)]
  exact (connects_append ..).2 ⟨_,connects_prefix W w t s.length s.length le_rfl,rfl,
    by simp [Connects,seedOfRun,rightCorner]⟩

#print axioms seedLayout_connects
end CWL.Geometry

/-! ProgramInput -/

/-! A concrete layer program takes canonical maximal seed edges, subdivides
them at the two row roots, and emits only tags from the fixed catalogue.
All emitted tags have non-pole actual endpoints supported on their
specified target carrier, independently of whether that carrier collapsed. -/
noncomputable section
open CW4 MvPolynomial Set
namespace CWL.Geometry
variable {σ : Type*} {m n L : ℕ}

def NextSeed.asEdge (s : NextSeed n) : SeedEdge n :=
  ⟨s.carrier,asSeed s.first,asSeed s.last,s.origin⟩

def IncomingSeedTag.asTag (s : IncomingSeedTag m) : TaggedEdge m (m+2) :=
  ⟨s.carrier,s.a,s.b,s.origin⟩

def programInput (L d : ℕ) (E : EndpointMask L) (w : Coord 2 L→ℝ)
    (seeds : List (NextSeed (2*d+1))) : List (TaggedEdge (2*d+1) (2*d+3)) :=
  seeds.flatMap (fun s => (incomingSeedTags (globalWire L d) (globalRows L d) (globalEnds E d) w
    s.asEdge).map IncomingSeedTag.asTag)

theorem path_on_carrier {old : Fin m→PWire σ} {rows : Fin 2→PRow σ} {ep : Fin 2→HomPoint σ}
    {u : σ→ℝ} (e : SeedEdge m)
    (ha : seedOn old rows ep u e e.a) (hb : seedOn old rows ep u e e.b) :
    ∀ q ∈ seedPath old rows ep u e, seedOn old rows ep u e q := by
  classical
  intro p hp
  unfold seedPath at hp
  split at hp
  · rename_i h₀
    have hc₀ := cutSeed_on e 0 h₀ ha hb
    split at hp
    · rename_i h₁
      have hc₁ := cutSeed_on e 1 h₁ ha hb
      split at hp <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false] <;> rcases hp with h|h|h|h <;> subst p <;> assumption
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h <;> subst p <;> assumption
  · split at hp
    · rename_i h₁
      have hc₁ := cutSeed_on e 1 h₁ ha hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h <;> subst p <;> assumption
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h <;> subst p <;> assumption

theorem seed_valid_pair {old : Fin m→PWire σ} {rows : Fin 2→PRow σ} {ep : Fin 2→HomPoint σ}
    {u : σ→ℝ} {s : NextSeed m} (ok : SeedReady old rows ep u s) :
    let e := s.asEdge
    seedValid old rows ep u e.a ∧ seedValid old rows ep u e.b ∧
      seedOn old rows ep u e e.a ∧ seedOn old rows ep u e e.b := by
  have ha := ok s.first (by simp)
  have hb := ok s.last (by simp)
  refine ⟨ha.1,hb.1,?_,?_⟩
  · obtain ⟨r,hr⟩ := ha.2; exact ⟨r,(lineAt_real u _ _).trans hr⟩
  · obtain ⟨r,hr⟩ := hb.2; exact ⟨r,(lineAt_real u _ _).trans hr⟩

theorem global_tag_endpoint {L d : ℕ} {w : Coord 2 L→ℝ} {E : EndpointMask L}
    (e : SeedEdge (2*d+1)) (p : SeedID (2*d+1)) (mask : Fin 2→Bool)
    (hvalid : seedValid (globalWire L d) (globalRows L d) (globalEnds E d) w p)
    (hon : seedOn (globalWire L d) (globalRows L d) (globalEnds E d) w e p) :
    let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds E d)
    GoodSite P (globalWire L (d+1)) w (seedCarrier e.carrier mask) (seedEvent p mask) := by
  let seed := seedAt (globalWire L d) (globalRows L d) (globalEnds E d) p
  have hd : eval w seed.den ≠ 0 := hvalid
  obtain ⟨r,hr⟩ := hon
  have hz : ((globalWire L d e.carrier).evaluate w).atParam r = seed.value w :=
    (lineAt_real w _ _).symm.trans hr
  obtain ⟨a,ha⟩ := mask_image_on_global_wire w d e.carrier mask (seed.value w) ⟨r,hz⟩
  refine ⟨hd,⟨a,?_⟩⟩
  change ((globalWire L (d+1) (seedCarrier e.carrier mask)).evaluate w).atParam a =
    (gateImage (globalRows L d) seed mask).value w
  rw [ha]; funext j; exact (gateImage_correct w _ seed hd mask j).symm

theorem program_input_ready (L d : ℕ) (E : EndpointMask L) (w : Coord 2 L→ℝ)
    (seeds : List (NextSeed (2*d+1)))
    (h : ∀ e ∈ seeds, SeedReady (globalWire L d) (globalRows L d) (globalEnds E d) w e) :
    let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds E d)
    ∀ q∈programInput L d E w seeds, Ready P (globalWire L (d+1)) w q := by
  intro P q hq
  obtain ⟨s,hs,sub⟩ := List.mem_flatMap.mp hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp sub
  obtain ⟨pq,hpq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hp,hq⟩ := seedPairs_mem hpq
  obtain ⟨vA,vB,cA,cB⟩ := seed_valid_pair (h s hs)
  have v := seedPath_valid s.asEdge vA vB cA cB
  have on := path_on_carrier s.asEdge cA cB
  exact ⟨global_tag_endpoint s.asEdge pq.1 _ (v _ hp) (on _ hp),
    global_tag_endpoint s.asEdge pq.2 _ (v _ hq) (on _ hq)⟩

private theorem flatMap_same {A B : Type*} (xs : List A) {f g : A→List B}
    (h : ∀ x∈xs, f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,h a (by simp),ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem program_input_same {u v : Coord 2 L→ℝ} {d : ℕ} (hd : d ≤ L)
    (h : historyCode u=historyCode v) (seeds : List (NextSeed (2*d+1)))
    (ok : ∀ e∈seeds, SeedReady (globalWire L d) (globalRows L d) (globalEnds (endpointMask u) d) u e) :
    programInput L d (endpointMask u) u seeds=programInput L d (endpointMask v) v seeds := by
  have e := congrArg Prod.fst h
  change endpointMask u=endpointMask v at e
  rw [←e]
  unfold programInput
  apply flatMap_same
  intro s hs
  obtain ⟨va,vb,ca,cb⟩ := seed_valid_pair (ok s hs)
  have H := incomingSeedTags_same (history_stage_agree h ⟨d,by omega⟩) s.asEdge va vb ca cb
  exact congrArg (List.map IncomingSeedTag.asTag) H

#print axioms program_input_ready
#print axioms program_input_same
end CWL.Geometry

/-! LayerProgram -/

/-! The finite layer program actually used by a width-two parameter array:
split at true gates, erase by earliest actual geometric contacts, reduce to
maximal runs, and expose the new source-to-surviving-run lookup. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial Set
variable {L : ℕ}

def programStack (L d : ℕ) (E : EndpointMask L) (w : Coord 2 L→ℝ)
    (seeds : List (NextSeed (2*d+1))) : List (TaggedEdge (2*d+1) (2*d+3)) :=
  (programInput L d E w seeds).foldl (snapPush (globalWire L d) (globalWire L (d+1))
    (globalRows L d) (globalEnds E d) w) []

def initSeed : NextSeed 1 := ⟨0,.inl 0,.inl 1,0⟩

def layerSeeds {L : ℕ} (w : Coord 2 L→ℝ) : (d : ℕ) → List (NextSeed (2*d+1))
  | 0 => [initSeed]
  | d+1 => seedLayout (globalWire L (d+1)) w (programStack L d (endpointMask w) w (layerSeeds w d))

def cellTable (w : Coord 2 L→ℝ) (d : ℕ) : ℕ→Option ℕ :=
  sourceLayout (globalWire L (d+1)) w (programStack L d (endpointMask w) w (layerSeeds w d))

def SeedValidity (w : Coord 2 L→ℝ) (d : ℕ) :=
  ∀ s∈layerSeeds w d, SeedReady (globalWire L d) (globalRows L d) (globalEnds (endpointMask w) d) w s

theorem init_valid (w : Coord 2 L→ℝ) : SeedValidity w 0 := by
  intro s hs
  have eqs : s=initSeed := by simpa [layerSeeds] using hs
  subst s
  intro p hp
  rcases (by simpa [initSeed] using hp : p=Sum.inl 0 ∨ p=Sum.inl 1) with rfl|rfl
  all_goals
    rw [seedAt_asSeed]
    change (eval w) 1 ≠ 0 ∧ _ ∈ _
    refine ⟨by simp,?_⟩
  · use 0; rw [show globalWire L 0 initSeed.carrier = polyAxis _ 0 from rfl,polyAxis_eval]
    rw [show cornerValue (globalWire L 0) (globalEnds (endpointMask w) 0) (.inl 0) =
        globalEnds (endpointMask w) 0 0 from rfl,history_endpoint_value _ _ (by omega)]
    funext j; fin_cases j <;> simp [run,inputTwo,axis]
  · use 1; rw [show globalWire L 0 initSeed.carrier = polyAxis _ 0 from rfl,polyAxis_eval]
    rw [show cornerValue (globalWire L 0) (globalEnds (endpointMask w) 0) (.inl 1) =
        globalEnds (endpointMask w) 0 1 from rfl,history_endpoint_value _ _ (by omega)]
    funext j; fin_cases j <;> simp [run,inputTwo,axis]

theorem program_step_same {u v : Coord 2 L→ℝ} {d : ℕ} (hd : d ≤ L)
    (hist : historyCode u=historyCode v) (same : layerSeeds u d=layerSeeds v d)
    (hu : SeedValidity u d) (hv : SeedValidity v d) :
    layerSeeds u (d+1)=layerSeeds v (d+1) ∧ cellTable u d=cellTable v d := by
  let E := endpointMask u
  have hE : E=endpointMask v := congrArg Prod.fst hist
  let seeds := layerSeeds u d
  have hp : programInput L d E u seeds=programInput L d E v seeds := by
    simpa only [←hE] using program_input_same hd hist seeds hu
  have okV : ∀ e∈seeds, SeedReady (globalWire L d) (globalRows L d) (globalEnds E d) v e := by
    dsimp [seeds]; rw [same,hE]; exact hv
  have vu := program_input_ready L d E u seeds hu
  have vv := program_input_ready L d E v seeds okV
  rw [←hp] at vv
  have hout := real_stage_tables (history_stage_agree hist ⟨d,by omega⟩) (programInput L d E u seeds) vu vv
  change seedLayout _ u (programStack L d E u seeds)=
    seedLayout _ v (programStack L d (endpointMask v) v (layerSeeds v d)) ∧
    sourceLayout _ u (programStack L d E u seeds)=
    sourceLayout _ v (programStack L d (endpointMask v) v (layerSeeds v d))
  rw [←hE,←same]
  dsimp only [programStack]
  change _=seedLayout _ v ((programInput L d E v seeds).foldl _ []) ∧
    _=sourceLayout _ v ((programInput L d E v seeds).foldl _ [])
  rw [←hp]
  exact hout

theorem program_history_identifies {u v : Coord 2 L→ℝ} (hist : historyCode u=historyCode v)
    (hu : ∀ d<L, SeedValidity u d) (hv : ∀ d<L, SeedValidity v d) :
    (∀ d ≤ L, layerSeeds u d=layerSeeds v d) ∧ (∀ d<L, cellTable u d=cellTable v d) := by
  have hs : ∀ d ≤ L, layerSeeds u d=layerSeeds v d := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro h
      exact (program_step_same (by omega) hist (ih (by omega)) (hu _ (by omega)) (hv _ (by omega))).1
  exact ⟨hs,fun d hd => (program_step_same hd.le hist (hs d hd.le) (hu d hd) (hv d hd)).2⟩

#print axioms init_valid
#print axioms program_history_identifies
end CWL.Geometry

/-! GroupDistinct -/

noncomputable section
namespace CWL.Geometry
variable {σ : Type*} {m n : ℕ}

theorem runHead_mono (W : Fin n→PWire σ) (u : σ→ℝ) (t : ℕ→TaggedEdge m n) :
    Monotone (runHead W u t) := monotone_nat_of_le_succ fun i => by
  rw [runHead]; split
  · exact (runHead_le W u t i).trans (by omega)
  · rfl

theorem terminal_head_strict (W : Fin n→PWire σ) (u : σ→ℝ) (t : ℕ→TaggedEdge m n)
    (k i j : ℕ) (hi : i∈terminalIndices W u t k) (hj : j∈terminalIndices W u t k) (hij : i<j) :
    runHead W u t i < runHead W u t j := by
  obtain ⟨_,hi'⟩ := (terminalIndices_spec W u t k i).1 hi
  have hj' := ((terminalIndices_spec W u t k j).1 hj).1
  have nz := hi'.resolve_left (by omega)
  have h := runHead_mono W u t (show i+1 ≤ j from hij)
  rw [runHead,if_pos nz] at h
  exact lt_of_le_of_lt (runHead_le W u t i) (by omega)

theorem seed_origins_nodup (W : Fin n→PWire σ) (w : σ→ℝ) (st : List (TaggedEdge m n)) :
    ((seedLayout W w st).map NextSeed.origin).Nodup := by
  classical
  cases st with
  | nil => simp [seedLayout]
  | cons e r =>
    let t := fun i => (e::r).getD i e
    change ((List.map (seedOfRun W w t r.length) (terminalIndices W w t r.length)).map NextSeed.origin).Nodup
    rw [List.map_map]
    apply List.pairwise_map.mpr
    have h : (terminalIndices W w t r.length).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    exact h.imp_of_mem (fun ha hb hij => (terminal_head_strict W w t r.length _ _ ha hb hij).ne)


theorem runHead_idempotent (W : Fin n→PWire σ) (u : σ→ℝ) (t : ℕ→TaggedEdge m n) :
    ∀ i, runHead W u t (runHead W u t i)=runHead W u t i := by
  intro i; induction i with
  | zero => rfl
  | succ i ih =>
    by_cases h : turnAt W u t i
    · have eq : runHead W u t (i+1)=i+1 := by rw [runHead,if_pos h]
      rw [eq,eq]
    · have eq : runHead W u t (i+1)=runHead W u t i := by rw [runHead,if_neg h]
      rw [eq]; exact ih

theorem runHead_between (W : Fin n→PWire σ) (u : σ→ℝ) (t : ℕ→TaggedEdge m n) (i q : ℕ)
    (lo : runHead W u t q ≤ i) (hi : i ≤ q) : runHead W u t i=runHead W u t q := by
  have a := runHead_mono W u t lo
  rw [runHead_idempotent] at a
  exact le_antisymm (runHead_mono W u t hi) a

theorem after_terminal (W : Fin n→PWire σ) (u : σ→ℝ) (t : ℕ→TaggedEdge m n) (k q j)
    (hq : q∈terminalIndices W u t k) (hj : j≤k) (h : q<j) :
    q < runHead W u t j := by
  have tr := ((terminalIndices_spec W u t k q).1 hq).2.resolve_left (by omega)
  have hm := runHead_mono W u t (show q+1≤j from h)
  rwa [runHead,if_pos tr] at hm

theorem same_group_iff_in_run (W : Fin n→PWire σ) (u : σ→ℝ) (t : ℕ→TaggedEdge m n) (k q i)
    (hq : q∈terminalIndices W u t k) (hi : i≤k) :
    runHead W u t i=runHead W u t q ↔ runHead W u t q ≤ i ∧ i ≤ q := by
  constructor
  · intro e; refine ⟨e ▸ runHead_le W u t i,?_⟩
    by_contra! h
    have b := after_terminal W u t k q i hq hi h
    rw [e] at b
    exact (not_lt_of_ge (runHead_le W u t q)) b
  · rintro ⟨a,b⟩; exact runHead_between W u t i q a b

theorem terminal_runs_separated (W : Fin n→PWire σ) (u : σ→ℝ) (t : ℕ→TaggedEdge m n) (k q r)
    (hq : q∈terminalIndices W u t k) (hr : r∈terminalIndices W u t k)
    (dif : runHead W u t q≠runHead W u t r) :
    q<runHead W u t r ∨ r<runHead W u t q := by
  rcases lt_trichotomy q r with h|h|h
  · exact Or.inl (after_terminal W u t k q r hq ((terminalIndices_spec W u t k r).1 hr).1 h)
  · exact (dif (congrArg (runHead W u t) h)).elim
  · exact Or.inr (after_terminal W u t k r q hr ((terminalIndices_spec W u t k q).1 hq).1 h)

#print axioms seed_origins_nodup
#print axioms same_group_iff_in_run
#print axioms terminal_runs_separated
end CWL.Geometry

/-! PositiveOrigins -/

/-! A zero-length incoming primitive cannot give rise to a nonzero survivor,
even when the point itself triggers a crop. Only genuinely positive input
pieces therefore need an injective source code. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n : ℕ}

theorem chosen_const_value {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {w}
    (s : List (TaggedEdge m n)) (z : TaggedEdge m n)
    (ok : ∀ i, Ready (HistAt old new rows ends) new w (selectTag s.get z i))
    {i : Fin s.length} {q : ContactID s.length}
    (hh : (TagBook w (HistAt old new rows ends) new s.get z).choose=some (i,q))
    (hz : ¬Positive (HistAt old new rows ends) w z) :
    vertex (HistAt old new rows ends) w (winnerSite s.get z q)=vertex (HistAt old new rows ends) w z.b := by
  classical
  let P := HistAt old new rows ends
  let xs := fun j => decodeEdge P new w (s.get j)
  let a := decodeEdge P new w z
  have hw := (PushBits.choose_wins hh).1
  change decide (validToken xs a q ∧ hitTest (xs i).seg (pointAt xs a q) ∧ hitTest a.seg (pointAt xs a q))=true at hw
  obtain ⟨v,_,hit⟩ := of_decide_eq_true hw
  obtain ⟨r,_,hr⟩ := (hitTest_iff ..).1 hit
  obtain ⟨_,hs⟩ := valid_site_of_token s.get z ok q v
  have ze : vertex P w z.a=vertex P w z.b := not_not.mp hz
  have eq : a.start=a.stop := congrArg (wireParam a.line) ze
  have hreal : a.seg.atParam r=a.seg.atParam 1 := by
    rw [a.param_rel,a.param_rel,eq]
    congr 1; ring
  exact hs.trans (hr.symm.trans (hreal.trans (ready_stop (ok none))))

theorem no_const_source {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {w}
    (s : List (TaggedEdge m n)) (z : TaggedEdge m n)
    (ok : ∀ i, Ready (HistAt old new rows ends) new w (selectTag s.get z i))
    (hz : ¬Positive (HistAt old new rows ends) w z) :
    ((snapPush old new rows ends w s z).map TaggedEdge.origin).Sublist (s.map TaggedEdge.origin) := by
  classical
  let P := HistAt old new rows ends
  have ze : vertex P w z.a=vertex P w z.b := not_not.mp hz
  change (HistAt old new rows ends z.a).value w = (HistAt old new rows ends z.b).value w at ze
  dsimp only [snapPush]; split
  · simp [keepPositive,ze]
  · rename_i i q h
    have hv := chosen_const_value s z ok h hz
    change (HistAt old new rows ends (winnerSite s.get z q)).value w = (HistAt old new rows ends z.b).value w at hv
    simp only [keepPositive,if_pos hv,List.append_nil,List.map_append]
    have ht := (List.take_sublist (i.val+1) s).map TaggedEdge.origin
    rw [List.take_succ_eq_append_getElem i.isLt,List.map_append,List.map_singleton] at ht
    split
    · simpa only [List.map_nil,List.append_nil] using
        (List.take_sublist i.val s).map TaggedEdge.origin
    · simpa only [List.map_singleton] using ht

def goodOrigins (P : SiteMap σ m n) (w : σ→ℝ) (input : List (TaggedEdge m n)) : List ℕ := by
  classical exact (input.filter (fun z => decide (Positive P w z))).map TaggedEdge.origin

theorem positive_origin_subsequence {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {w}
    (input initial : List (TaggedEdge m n))
    (hi : ∀e∈input, Ready (HistAt old new rows ends) new w e)
    (hs : ∀e∈initial, Ready (HistAt old new rows ends) new w e) :
    ((input.foldl (snapPush old new rows ends w) initial).map TaggedEdge.origin).Sublist
       (initial.map TaggedEdge.origin ++ goodOrigins (HistAt old new rows ends) w input) := by
  classical
  let P := HistAt old new rows ends
  induction input generalizing initial with
  | nil => simp [goodOrigins]
  | cons z zs ih =>
    have hz := hi z (by simp)
    have ok (i) : Ready P new w (selectTag initial.get z i) := by
      cases i with
      | none => exact hz
      | some i => exact hs _ (List.get_mem ..)
    have sub := ih _ (fun e he => hi e (by simp [he])) (snapPush_ready initial z hs hz)
    refine sub.trans ?_
    by_cases zp : Positive P w z
    · have ht := (snap_origins (old:=old) (new:=new) (rows:=rows) (ends:=ends) (u:=w) initial z).append_right
        (goodOrigins P w zs)
      simpa only [goodOrigins,List.filter_cons,if_pos (decide_eq_true zp),List.map_cons,
        List.append_assoc,List.singleton_append,P] using ht
    · have ht := (no_const_source initial z ok zp).append_right (goodOrigins P w zs)
      simpa only [goodOrigins,List.filter_cons,decide_eq_false zp,Bool.false_eq_true,if_false,P] using ht

#print axioms positive_origin_subsequence
end CWL.Geometry

/-! LayoutCard -/

/-! A direct size bound on the very list emitted by the finite program:
one final endpoint and at most one turn with each ordered carrier pair.
The proof uses injectivity only on boundaries of positive retained pieces. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial Set
variable {σ : Type*} {m n : ℕ}

def turnKey (t : ℕ→TaggedEdge m n) (k i : ℕ) : Option (Fin n × Fin n) :=
  if i=k then none else some ((t i).carrier,(t (i+1)).carrier)

theorem seed_layout_card {P : SiteMap σ m n} {W : Fin n→PWire σ}
    {u : σ→ℝ} (e : TaggedEdge m n) (rs : List (TaggedEdge m n))
    (ok : ∀ z∈e::rs, Ready P W u z)
    (join : ∀ i<rs.length, vertex P u ((e::rs).getD i e).b=vertex P u ((e::rs).getD (i+1) e).a)
    (one : ∀ i<rs.length, ∀ j<rs.length, vertex P u ((e::rs).getD i e).b=
      vertex P u ((e::rs).getD j e).b → i=j) :
    (seedLayout W u (e::rs)).length ≤ n^2+1 := by
  classical
  let k := rs.length
  let t := fun j => (e::rs).getD j e
  let term := terminalIndices W u t k
  have HD : term.Nodup := List.nodup_range.filter _
  have mem (i : ℕ) (hi : i≤k) : t i ∈ e::rs :=
    getD_mem (by simp only [List.length_cons]; exact Nat.lt_succ_of_le hi) e
  let F := fun q => turnKey t k q
  have uniq (i : ℕ) (hi : i∈term) (j : ℕ) (hj : j∈term) (eq : F i=F j) : i=j := by
    obtain ⟨lei,sti⟩ := (terminalIndices_spec W u t k i).mp hi
    obtain ⟨lej,stj⟩ := (terminalIndices_spec W u t k j).mp hj
    by_cases ie : i=k
    · by_cases je : j=k
      · exact ie.trans je.symm
      · simp [F,turnKey,ie,je] at eq
    · by_cases je : j=k
      · simp [F,turnKey,ie,je] at eq
      · have li : i<k := by omega
        have lj : j<k := by omega
        have same : ((t i).carrier,(t (i+1)).carrier)=((t j).carrier,(t (j+1)).carrier) := by
          simpa [F,turnKey,ie,je] using eq
        let eps : Fin 2→HomPoint σ := fun _ => ⟨fun _ => 0,1⟩
        have a := transverse_seed_correct (ends:=eps) (ok _ (mem i lei)) (ok _ (mem (i+1) li))
          (join i li) (sti.resolve_left ie)
        have b := transverse_seed_correct (ends:=eps) (ok _ (mem j lej)) (ok _ (mem (j+1) lj))
          (join j lj) (stj.resolve_left je)
        apply one i li j lj
        exact a.2.symm.trans ((congrArg (fun z => (cornerValue W eps (.inr z)).value u) same).trans b.2)
  have nodup := HD.map_on uniq
  have le := List.Nodup.length_le_card nodup
  change (term.map (seedOfRun W u t k)).length≤n^2+1
  simpa [List.length_map,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,pow_two] using le

#print axioms seed_layout_card
end CWL.Geometry
