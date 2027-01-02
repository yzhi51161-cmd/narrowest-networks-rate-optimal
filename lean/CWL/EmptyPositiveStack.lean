import CWL.PositiveChain

/-! The tagged stack is empty when every retained geometric occurrence is
constant. The original stack still has a real initial input. Its exact
earliest/latest push projects to appending the whole incoming positive
segment (or the empty positive list). -/
noncomputable section
namespace CWL
open CW4 Set Geometry

theorem GeoTraceList.endpoints_equal_of_empty_positive
    {z : ℝ → V 2} {a b : ℝ} {K : Set ℝ} {ls : List (Wire 2)}
    (T : GeoTraceList z a b K ls) (he : keepNonconstant ls = []) :
    z a=z b := by
  induction T with
  | single P =>
    by_contra H
    rw [keepNonconstant_cons_nonconst P H] at he
    exact List.noConfusion he
  | @cons a b c d K ls P hbc hg T ih =>
    by_cases hP : z a=z b
    · rw [keepNonconstant_cons_const P hP] at he
      exact hP.trans (hg.trans (ih he))
    · rw [keepNonconstant_cons_nonconst P hP] at he
      exact False.elim (List.noConfusion he)

theorem empty_positive_contact {z : ℝ → V 2} {a u v : ℝ} {K : Set ℝ} {ls : List (Wire 2)}
    (T : GeoTraceList z a u K ls) (hEmpty : keepNonconstant ls=[])
    (P : GeoPiece z u v) {c d : ℝ} (hcontact : EarliestLatest z K P.domain c d) :
    c=a ∧ z d=z u := by
  have he := T.endpoints_equal_of_empty_positive hEmpty
  have hca : c ≤ a := hcontact.earliest a T.chain.ordered.2.1 u P.first he
  have hac : a ≤ c := (T.chain.ordered.1 hcontact.old_mem).1
  have hc := le_antisymm hca hac
  exact ⟨hc,hcontact.state_eq.symm.trans (by rw [hc,he])⟩

/-- Empty-tag replay is compatible with actual original-domain trimming,
even if the incoming constant piece has many original representatives. -/
theorem empty_positive_trim {z : ℝ → V 2} {a u v : ℝ} {K : Set ℝ} {ls : List (Wire 2)}
    (T : GeoTraceList z a u K ls) (hEmpty : keepNonconstant ls=[])
    (P : GeoPiece z u v) {c d : ℝ} (hc : EarliestLatest z K P.domain c d) :
    ∃ out : List (Wire 2),
      GeoTraceList z a v (trimTrace K P.domain c d) out ∧
      keepNonconstant out = keepNonconstant [GeometricSegment P] := by
  obtain ⟨hca,hd⟩ := empty_positive_contact T hEmpty P hc
  subst c
  let R := P.clip hc.new_mem P.last (P.ordered hc.new_mem).2
  let Q := GeoPiece.point z a
  have hle : a ≤ d := (T.chain.ordered.1 T.chain.ordered.2.1).2.trans (P.ordered hc.new_mem).1
  let out := [GeometricSegment Q,GeometricSegment R]
  have hChain := GeoTraceList.cons Q hle hc.state_eq (GeoTraceList.single R)
  have hK : K ∩ Iic a = {a} := by
    ext x; constructor
    · intro h
      exact mem_singleton_iff.mpr (le_antisymm h.2 (T.chain.ordered.1 h.1).1)
    · intro h
      rw [mem_singleton_iff.mp h]
      exact ⟨T.chain.ordered.2.1,by simp⟩
  have hR : R.domain = P.domain ∩ Ici d := by
    ext x; constructor
    · intro h; exact ⟨h.1,h.2.1⟩
    · intro h; exact ⟨h.1,h.2,(P.ordered h.1).2⟩
  have hseg : GeometricSegment R=GeometricSegment P := by simp [GeometricSegment,hd]
  refine ⟨out,?_,?_⟩
  · simpa only [out,Q,GeoPiece.point,trimTrace,hK,hR] using hChain
  · rw [show out = GeometricSegment Q :: [GeometricSegment R] from rfl,
      keepNonconstant_cons_const Q rfl,hseg]

#print axioms empty_positive_trim
end CWL
