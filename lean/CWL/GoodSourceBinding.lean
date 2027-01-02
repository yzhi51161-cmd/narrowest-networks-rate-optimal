import CWL.PrescribedTraceStage

/-! The endpoint charges ensure every surviving input belongs to exactly
one prescribed source, and to the open interior of its positive retained
record. No multiplicity of source ownership on coincident supports. -/
noncomputable section
namespace CWL
open CW4 Set Geometry

theorem visitEndpoints_mem {z : ℝ→V 2} {H : Set ℝ} {xs : List (PrescribedInput z H)}
    {P : PrescribedInput z H} (h : P∈xs) :
    z P.first∈visitEndpoints xs ∧ z P.last∈visitEndpoints xs := by
  classical
  unfold visitEndpoints
  exact ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨P,h,by simp⟩),
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨P,h,by simp⟩)⟩

theorem recordEndpoints_mem {z : ℝ→V 2} {rs : List Piece} {r : Piece} (hr : r∈rs) :
    z r.lo∈recordEndpoints z rs ∧ z r.hi∈recordEndpoints z rs := by
  classical
  unfold recordEndpoints
  exact ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,by simp⟩),
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,by simp⟩)⟩

private theorem source_record_geom {z : ℝ→V 2} {orig : ℕ→Set ℝ}
    {a b : ℝ} {K : Set ℝ} {rs : List Piece} (T : TaggedTrace z orig a b K rs) :
    ∀ r∈rs, ∃ P : GeoPiece z r.lo r.hi,
      P.domain=orig r.source∩Icc r.lo r.hi ∧ P.domain⊆K := by
  induction T with
  | single P id hdom =>
    intro p hp
    have h := List.mem_singleton.mp hp
    subst p
    exact ⟨P,hdom,Subset.rfl⟩
  | cons P id hdom hbc hg T ih =>
    intro p hp
    rcases List.mem_cons.mp hp with h|h
    · subst p; exact ⟨P,hdom,subset_union_left⟩
    · obtain ⟨Q,hQ,hsub⟩ := ih p h
      exact ⟨Q,hQ,hsub.trans subset_union_right⟩

/-- Every retained record containing a good input lies on a genuine
nonconstant oriented segment, and the input's state is strictly in the
interior rather than at one of its two end values. -/
theorem TaggedTrace.good_positive_record {z : ℝ→V 2} {orig : ℕ→Set ℝ}
    {a b : ℝ} {K : Set ℝ} {rs : List Piece} {x : ℝ}
    (T : TaggedTrace z orig a b K rs) (hx : x∈K)
    (havoid : z x∉recordEndpoints z rs) :
    ∃ r∈rs, x∈orig r.source ∩ Ioo r.lo r.hi ∧
      z r.lo ≠ z r.hi ∧ ∃ t∈Ioo (0:ℝ) 1, z x=(recordWire z r).atParam t := by
  rw [T.record_domain] at hx
  obtain ⟨r,hr,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨P,hP,_⟩ := source_record_geom T r hr
  have hxP : x∈P.domain := by rw [hP]; exact hx
  obtain ⟨hlo,hhi⟩ := recordEndpoints_mem (z:=z) hr
  have hxlo : z x≠z r.lo := fun h => havoid (h.symm ▸ hlo)
  have hxhi : z x≠z r.hi := fun h => havoid (h.symm ▸ hhi)
  have hne : z r.lo≠z r.hi := by
    intro h
    exact hxlo (P.constant_value h x hxP)
  let U := source_of_piece P
  have hp := U.bounded x hxP
  have hEq : z x=(recordWire z r).atParam (U.param x) := U.correct x hxP
  have h₀ : U.param x≠0 := by
    intro h
    rw [h] at hEq
    exact hxlo (by simpa [recordWire,Wire.atParam] using hEq)
  have h₁ : U.param x≠1 := by
    intro h
    rw [h] at hEq
    exact hxhi (by simpa [recordWire,Wire.atParam] using hEq)
  refine ⟨r,hr,⟨hx.1,?_,?_⟩,hne,U.param x,⟨lt_of_le_of_ne hp.1 h₀.symm,lt_of_le_of_ne hp.2 h₁⟩,hEq⟩
  · exact lt_of_le_of_ne hx.2.1 (fun h => hxlo (congrArg z h.symm))
  · exact lt_of_le_of_ne hx.2.2 (fun h => hxhi (congrArg z h))

#print axioms visitEndpoints_mem
#print axioms recordEndpoints_mem
#print axioms TaggedTrace.good_positive_record
end CWL
