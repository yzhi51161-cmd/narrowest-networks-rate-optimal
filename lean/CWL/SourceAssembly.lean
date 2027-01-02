import CWL.ProgramSource
import CWL.LayerExecution
import CWL.TagRunBridge

/-! Numeric endpoint agreement, support validity, and adjacency for the
actual finite stack at a named layer. -/
noncomputable section
namespace CWL.Geometry
open CW4 Set MvPolynomial
variable {L : ℕ}

theorem program_stage_facts (w : Coord 2 L→ℝ) (sep : scalarTwo w 0 ≠ scalarTwo w 1)
    (d : ℕ) (hd : d<L) :
    let E := endpointMask w
    let st := programStack L d E w (layerSeeds w d)
    let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds E d)
    let ep := globalEnds E (d+1)
    st ≠ [] ∧ (∀ e∈st, Ready P (globalWire L (d+1)) w e) ∧
      (∀ e∈st, Positive P w e) ∧
      Links P w ((ep 0).value w) ((ep 1).value w) st := by
  intro E st P ep
  obtain ⟨ok,connected⟩ := actual_program_invariants w sep d hd.le
  let input := programInput L d E w (layerSeeds w d)
  have hI := program_input_ready L d E w (layerSeeds w d) ok
  have link := physical_program_links connected ok
  dsimp only at link
  rw [weighted_relu_endpoint w d hd 0,weighted_relu_endpoint w d hd 1] at link
  have trueLinks : Links P w ((ep 0).value w) ((ep 1).value w) input := link
  have hOut : Links P w ((ep 0).value w) ((ep 1).value w) st :=
    replay_links [] input (mid:=((ep 0).value w)) (by rfl) trueLinks
  exact ⟨links_nonempty hOut (different_layer_endpoints w sep (d+1) hd),
    replay_ready _ _ hI (by simp),replay_positive _ _ (by simp),hOut⟩

theorem program_cons_facts (w : Coord 2 L→ℝ) (sep : scalarTwo w 0 ≠ scalarTwo w 1)
    (d : ℕ) (hd : d<L) (f : TaggedEdge (2*d+1) (2*d+3))
    (rs : List (TaggedEdge (2*d+1) (2*d+3)))
    (eqS : programStack L d (endpointMask w) w (layerSeeds w d)=f::rs) :
    let E := endpointMask w
    let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds E d)
    let ep := globalEnds E (d+1)
    let t := fun k=>(f::rs).getD k f
    (∀ k≤rs.length, Ready P (globalWire L (d+1)) w (t k)) ∧
    (∀ k≤rs.length, vertex P w (t k).a≠vertex P w (t k).b) ∧
    (∀ k<rs.length, vertex P w (t k).b=vertex P w (t (k+1)).a) ∧
    (eval w (ep 0).den ≠ 0 ∧ (ep 0).value w=vertex P w (t 0).a) ∧
    (eval w (ep 1).den ≠ 0 ∧ (ep 1).value w=vertex P w (t rs.length).b) := by
  intro E P ep t
  have facts := program_stage_facts w sep d hd
  dsimp only at facts
  rw [eqS] at facts
  obtain ⟨_,ok,pos,link⟩ := facts
  have hm (i : ℕ) (hi : i≤rs.length) : t i∈f::rs :=
    getD_mem (by simp; omega) f
  exact ⟨fun i hi => ok _ (hm i hi),fun i hi=>pos _ (hm i hi),links_next link f,
    ⟨by simp [ep,globalEnds],link.1⟩,
    ⟨by simp [ep,globalEnds],(links_last link f).symm⟩⟩

#print axioms program_stage_facts
#print axioms program_cons_facts
end CWL.Geometry

/-! Locating a true non-exceptional sample on the surviving signed
primitive. No injectivity is assumed for all original labels (in
particular the stationary primitives may have colliding trits). -/
noncomputable section
namespace CWL
open Set CW4 Geometry

theorem TagAlignment.retained_source {α : Type} {z : ℝ→V 2}
    {orig : ℕ→Set ℝ} {ps : List Piece} {a b : ℝ} {K : Set ℝ}
    (T : TaggedTrace z orig a b K ps) {xs : List α}
    {code : ℕ→ℕ} {lab : α→ℕ} {geo : α→Wire 2}
    (A : TagAlignment z ps xs code lab geo)
    {x : ℝ} (hx : x∈K) (excluded : ∀ p∈ps, z x≠z p.lo) :
    ∃ i : Fin xs.length, x∈orig (A.physicalRecord i).source ∩
      Icc (A.physicalRecord i).lo (A.physicalRecord i).hi := by
  have hm := hx
  rw [T.record_domain] at hm
  obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp hm
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hp
  obtain ⟨P,hd,_⟩ := T.run_record_geo p hp
  have hn : z p.lo≠z p.hi := by
    intro e
    exact excluded p hp (P.constant_value e x (hd.symm ▸ hx'))
  have hjpos : decide (z (ps.get j).lo ≠ z (ps.get j).hi)=true := by rw [hj]; exact decide_eq_true hn
  obtain ⟨k,hk⟩ := A.positions.allTrue j hjpos
  let i : Fin xs.length := Fin.cast A.len.symm k
  have hrec : A.physicalRecord i = p := by
    change ps.get (A.positions.index (Fin.cast A.len (Fin.cast A.len.symm k))) = _
    simpa [hk] using hj
  exact ⟨i,hrec.symm ▸ hx'⟩

theorem TagAlignment.prescribed_location {z : ℝ→V 2} {H K : Set ℝ}
    {a b : ℝ} (inputs : List (PrescribedInput z H)) {ps : List Piece}
    (T : TaggedTrace z (prescribedOrigins a inputs) a b K ps) (chron : Chronological (1+inputs.length) ps)
    {m n : ℕ} (tags stack : List (TaggedEdge m n)) (hlen : tags.length=inputs.length)
    {seg : TaggedEdge m n→Wire 2}
    (A : TagAlignment z ps stack (visitOrigin 1 tags) TaggedEdge.origin seg)
    {x : ℝ} (hx : x∈K) (hne : x≠a) (excluded : ∀ p∈ps,z x≠z p.lo) :
    ∃ (i : Fin stack.length) (j : Fin inputs.length),
      x∈prescribedOrigins a inputs (A.physicalRecord i).source∩
        Icc (A.physicalRecord i).lo (A.physicalRecord i).hi ∧
      x∈(inputs.get j).piece.domain ∧
      (stack.get i).origin=(tags.get (Fin.cast hlen.symm j)).origin := by
  obtain ⟨i,hm⟩ := A.retained_source T hx excluded
  let k := (A.physicalRecord i).source
  have hbound : k<1+inputs.length :=
    chron.id_invariant.2 k (List.mem_map.mpr ⟨A.physicalRecord i,List.get_mem ..,rfl⟩)
  have hk : k ≠ 0 := by
    intro e
    have hx' : x∈prescribedOrigins a inputs k := hm.1
    rw [e] at hx'
    exact hne (mem_singleton_iff.mp hx')
  let j : Fin inputs.length := ⟨k-1,by omega⟩
  have he : k=1+j.val := by dsimp [j]; omega
  refine ⟨i,j,hm,?_,?_⟩
  · have hx' : x∈prescribedOrigins a inputs k := hm.1
    rwa [he,prescribedOrigins_at a inputs j.val j.isLt] at hx'
  · change (stack.get i).origin=_
    calc
      _ = visitOrigin 1 tags k := A.physical_source i
      _ = _ := by rw [he,visitOrigin_at 1 tags j.val (hlen.symm ▸ j.isLt)] <;> rfl

/-- Apply the local seed-pair gate semantics to the actual positive
raw source of a good input. The sole semantic input is per *prescribed*
primitive, before stack erasure; no lookup of a surviving source or
its identifier is assumed. -/
theorem TagAlignment.certified_source {z : ℝ→V 2} {H K : Set ℝ} {a b : ℝ}
    (inputs : List (PrescribedInput z H)) {ps : List Piece}
    (T : TaggedTrace z (prescribedOrigins a inputs) a b K ps)
    (chron : Chronological (1+inputs.length) ps)
    {m n : ℕ} (tags stack : List (TaggedEdge m n)) (code : ℝ→ℕ) (good : ℝ→Prop)
    {seg : TaggedEdge m n→Wire 2}
    (A : TagAlignment z ps stack (visitOrigin 1 tags) TaggedEdge.origin seg)
    (sem : List.Forall₂ (fun (P : PrescribedInput z H) (tag : TaggedEdge m n) =>
      ∀ x ∈ P.piece.domain, good x → z x≠z P.first → z x≠z P.last → tag.origin=code x) inputs tags)
    {x : ℝ} (hx : x∈K) (gx : good x) (hne : x≠a)
    (rawEnds : ∀ p∈ps, z x≠z p.lo)
    (inputEnds : ∀ P∈inputs, z x≠z P.first ∧ z x≠z P.last) :
    ∃ i : Fin stack.length, x∈prescribedOrigins a inputs (A.physicalRecord i).source ∩
      Icc (A.physicalRecord i).lo (A.physicalRecord i).hi ∧ (stack.get i).origin=code x := by
  obtain ⟨i,j,raw,inside,lab⟩ :=
    A.prescribed_location inputs T chron tags stack sem.length_eq.symm hx hne rawEnds
  let k := Fin.cast sem.length_eq j
  have h := sem.get j.isLt k.isLt
  have ends := inputEnds _ (List.get_mem _ j)
  exact ⟨i,raw,lab.trans (h x inside gx ends.1 ends.2)⟩

#print axioms TagAlignment.certified_source
#print axioms TagAlignment.retained_source
#print axioms TagAlignment.prescribed_location
end CWL

/-! A bound for the actual canonical next-depth list, from its equality
with the very original-domain chronological execution being iterated. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

private theorem aligned_ends_inj {z : ℝ→Vec 2} {K : Set ℝ} (hn : NoReturn z K)
    {I : Type} [LinearOrder I] (lo hi : I→ℝ) (hl : ∀ i,lo i∈K) (hh : ∀ i,hi i∈K)
    (dur : ∀ i,lo i≤hi i) (order : ∀ i j,i<j → hi i≤lo j)
    (moving : ∀ i,z (lo i)≠z (hi i)) : Function.Injective (fun i => z (hi i)) := by
  have ne (i j : I) (lt : i<j) : z (hi i) ≠ z (hi j) := by
    intro eq
    have q := hn (hh i) (hh j) (hl j) (order i j lt) (dur j) eq
    exact moving j (q.trans eq)
  intro i j e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (ne i j lt e).elim
  · exact eq
  · exact (ne j i gt e.symm).elim

/-- The lengths of the finite tagged seed lists, not just of some abstract
minimal polygonal representation, are quadratically bounded. -/
private theorem aligned_seed_card_core {σ : Type*} {m n : ℕ} {P : SiteMap σ m n} {W : Fin n→PWire σ}
    {u : σ→ℝ} (e : TaggedEdge m n) (rs : List (TaggedEdge m n))
    (ok : ∀ t∈e::rs,Ready P W u t)
    (join : ∀ i<rs.length,vertex P u ((e::rs).getD i e).b =
      vertex P u ((e::rs).getD (i+1) e).a)
    {z : ℝ→Vec 2} {K : Set ℝ} (hn : NoReturn z K)
    (lo hi : Fin (e::rs).length→ℝ)
    (hl : ∀ i,lo i∈K) (hh : ∀ i,hi i∈K) (dur : ∀ i,lo i≤hi i)
    (order : ∀ i j,i<j → hi i≤lo j) (moving : ∀ i,z (lo i)≠z (hi i))
    (matchHi : ∀ i, z (hi i)=vertex P u ((e::rs).getD i.val e).b) :
    (seedLayout W u (e::rs)).length ≤ n^2+1 := by
  apply seed_layout_card e rs ok join
  intro i hi' j hj' eq
  let a : Fin (e::rs).length := ⟨i,by simp;omega⟩
  let b : Fin (e::rs).length := ⟨j,by simp;omega⟩
  have inj := aligned_ends_inj hn lo hi hl hh dur order moving
  exact congrArg Fin.val (inj ((matchHi a).trans (eq.trans (matchHi b).symm)))


theorem alignment_of_layer_replay
    {σ : Type*} {m n : ℕ} {P : SiteMap σ m n} {W : Fin n→PWire σ}
    {u : σ→ℝ} {z : ℝ→Vec 2} {ps : List Piece} {N : ℕ} {tags : List (TaggedEdge m n)}
    (f : ℕ→ℕ) (H : Chronological N ps)
    (eq : labeledNumericalStack P W u tags =
      (movingGeometry (rawGeometry z ps)).map (fun p=>(f p.1,p.2))) :
    Nonempty (TagAlignment z ps tags f TaggedEdge.origin (numericalEdge P W u)) := by
  apply TagAlignment.of_moving z ps tags f TaggedEdge.origin (numericalEdge P W u) H
  exact eq.trans (relabel_moving_view z f ps)

theorem aligned_seed_count {σ : Type*} {m n : ℕ} {P : SiteMap σ m n} {W : Fin n→PWire σ}
    {u : σ→ℝ} {z : ℝ→Vec 2} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) (hn : NoReturn z K)
    (e : TaggedEdge m n) (rs : List (TaggedEdge m n)) (f : ℕ→ℕ)
    (A : TagAlignment z ps (e::rs) f TaggedEdge.origin (numericalEdge P W u))
    (ok : ∀ t∈e::rs,Ready P W u t)
    (join : ∀ i<rs.length,vertex P u ((e::rs).getD i e).b =
      vertex P u ((e::rs).getD (i+1) e).a) :
    (seedLayout W u (e::rs)).length ≤ n^2+1 := by
  have mem (i : Fin (e::rs).length) : A.physicalRecord i∈ps := List.get_mem ..
  have both (i : Fin (e::rs).length) :
      (A.physicalRecord i).lo∈K ∧ (A.physicalRecord i).hi∈K := by
    obtain ⟨Q,_,hsub⟩ := T.run_record_geo _ (mem i)
    exact ⟨hsub Q.first,hsub Q.last⟩
  apply aligned_seed_card_core e rs ok join hn
    (fun i=>(A.physicalRecord i).lo) (fun i=>(A.physicalRecord i).hi)
    (fun i=>(both i).1) (fun i=>(both i).2) (fun i=>(A.physicalRecord i).ordered)
  · intro i j hij
    exact List.pairwise_iff_getElem.mp T.run_record_order _ _ (A.rawIndex i).isLt (A.rawIndex j).isLt
      (A.rawIndex_mono hij)
  · exact A.physical_positive
  · intro i
    have he := (A.physical_last i).trans (ready_stop (ok _ (List.get_mem (e::rs) i)))
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some] using he

theorem actual_aligned_seed_count {L d : ℕ} (w : Coord 2 L→ℝ)
    (sep : scalarTwo w 0≠scalarTwo w 1) (hd : d<L) {z : ℝ→Vec 2}
    {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) (hn : NoReturn z K) (f : ℕ→ℕ)
    (N : ℕ) (H : Chronological N ps)
    (eq : let E := endpointMask w
          let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds E d)
          let st := programStack L d E w (layerSeeds w d)
          labeledNumericalStack P (globalWire L (d+1)) w st =
            (movingGeometry (rawGeometry z ps)).map (fun p=>(f p.1,p.2))) :
    (layerSeeds w (d+1)).length≤(2*(d+1)+1)^2+1 := by
  let E := endpointMask w
  let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds E d)
  let W := globalWire L (d+1)
  let st := programStack L d E w (layerSeeds w d)
  have h := program_stage_facts w sep d hd
  change st≠[] ∧ (∀ e∈st,Ready P W w e) ∧ (∀ e∈st, Positive P w e) ∧
    Links P w ((globalEnds E (d+1) 0).value w) ((globalEnds E (d+1) 1).value w) st at h
  have A := alignment_of_layer_replay f H eq
  change (seedLayout W w st).length ≤ _
  cases hs : st with
  | nil => simp [seedLayout]
  | cons e rs =>
    rw [hs] at h
    change Nonempty (TagAlignment z ps st f TaggedEdge.origin (numericalEdge P W w)) at A
    rw [hs] at A
    exact aligned_seed_count T hn e rs f A.some h.2.1 (links_next h.2.2.2 e)

#print axioms actual_aligned_seed_count
#print axioms aligned_seed_count
end CWL.Geometry
