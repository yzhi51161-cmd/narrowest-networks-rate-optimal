import CW2.MergeCoarse
import CW2.CoarseGrid2

noncomputable section
namespace CW2

theorem core_knots_subset2 (s a v : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    ∀ x∈knotPoints s [(2*a,v)], x∈knotPoints s (coarse2Core a u i) := by
  intro x hx
  simp only [knotPoints,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e|e
  · subst x; exact knotPoints_start _ _
  · subst x
    rw [←coarse2Core_widths a u i]
    exact knotPoints_end _ _

theorem prefix_knots_subset2 (a η : ℝ) (u : ℕ→ℕ→ℝ) (code : ℕ→ℝ) (m : ℕ) :
    ∀ x∈knotPoints 0 ((prefixLegs η (2*a) code m).map Leg.horizontal),
      x∈knotPoints 0 (coarse2Prefix a u m) := by
  induction m with
  | zero => simp [prefixLegs,coarse2Prefix]
  | succ i ih =>
    intro x hx
    simp only [prefixLegs,List.map_append,List.map_cons,List.map_nil] at hx
    rw [knotPoints_append] at hx
    unfold coarse2Prefix
    rw [List.append_assoc,knotPoints_append]
    have hwidth : widths ((prefixLegs η (2*a) code i).map Leg.horizontal) =
        widths (coarse2Prefix a u i) := by
      rw [horizontal_widths,(prefix_sums η (2*a) code i).1,coarse2Prefix_widths]
      rfl
    rcases hx with h | h
    · exact Or.inl (ih x h)
    · right
      change x∈knotPoints (0+widths ((prefixLegs η (2*a) code i).map Leg.horizontal))
        ([ (coreLeg η (2*a) i).horizontal ] ++ [ (joinLeg η (2*a) code i).horizontal ]) at h
      rw [hwidth,knotPoints_append] at h
      rw [knotPoints_append,coarse2Core_widths]
      rcases h with h|h
      · left; exact core_knots_subset2 _ _ _ u i x h
      · right
        simpa [widths,knotPoints,Leg.horizontal,coreLeg,joinLeg,coarse2Gap] using h

/-- In the final horizontal coordinate every loader knot is a coarse knot.
Thus adding the coarse correction to the last inverse shear creates no
extra breakpoints. -/
theorem merge_coarse_knots2 (a η : ℝ) (code : ℕ→ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) :
    ∀ x∈(layoutG η (2*a) code m).knots.map Prod.fst,
      x∈(globalCoarse2 a u m).knots.map Prod.fst := by
  intro x hx
  simp only [layoutG,codeSpline,globalCoarse2,polyline_points,rowLegs,List.map_append,List.map_cons,List.map_nil] at hx ⊢
  rw [coarse2All,knotPoints_append]
  rw [knotPoints_append] at hx
  rcases hx with h|h
  · exact Or.inl (prefix_knots_subset2 a η u code m x h)
  · right
    have hwidth : widths ((prefixLegs η (2*a) code m).map Leg.horizontal) =
        widths (coarse2Prefix a u m) := by
      rw [horizontal_widths,(prefix_sums η (2*a) code m).1,coarse2Prefix_widths]
      rfl
    rw [hwidth] at h
    exact core_knots_subset2 _ _ _ u m x h


end CW2
