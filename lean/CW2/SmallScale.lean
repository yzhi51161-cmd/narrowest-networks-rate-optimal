import CW2.CoreCoordinates

noncomputable section
namespace CW2

/-- One positive scale simultaneously meets any finite list of linear
smallness requirements; coefficients may have either sign or be zero. -/
theorem choose_small_scale (constraints : List (ℝ×ℝ))
    (hpos : ∀ v∈constraints, 0<v.2) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ ∀ v∈constraints, ε*|v.1|<v.2 := by
  induction constraints with
  | nil => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨t,ht,ht1,hL⟩ := ih (fun v hv => hpos v (List.mem_cons_of_mem a hv))
    have ha := hpos a (by simp)
    let u := a.2 / (2*(1+|a.1|))
    have hu : 0<u := div_pos ha (by positivity)
    refine ⟨min t u,lt_min ht hu,(min_le_left _ _).trans ht1,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with e | e
    · subst v
      have hx : (min t u)*|a.1| ≤ u*|a.1| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      apply lt_of_le_of_lt hx
      have e : u*(2*(1+|a.1|))=a.2 :=
        div_mul_cancel₀ _ (ne_of_gt (by positivity))
      nlinarith [mul_nonneg hu.le (abs_nonneg a.1)]
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans_lt (hL _ e)

end CW2
