import CW2.Marker

noncomputable section
namespace CW2

theorem tooth_bounds {r : ℝ} (hr : 0 < r) (c x : ℝ) :
    0 ≤ tooth c r x ∧ tooth c r x ≤ 1 := by
  have h : 0 ≤ |x-c|/r := div_nonneg (abs_nonneg _) hr.le
  exact ⟨le_max_right _ _,max_le (by linarith) zero_le_one⟩

theorem teeth_bounds (a off : ℝ) {r : ℝ} (hr : 0 < r) (m : ℕ) (x : ℝ) :
    0 ≤ (teeth a off r m).run x ∧ (teeth a off r m).run x ≤ (m : ℝ) := by
  induction m with
  | zero => simp [teeth,HingeSum.run,hingeTerms]
  | succ n ih =>
    rw [teeth,HingeSum.run_plus,toothSpline_run hr]
    have ht := tooth_bounds hr (edge a n+off) x
    exact ⟨add_nonneg ih.1 ht.1,by push_cast; linarith [ih.2,ht.2]⟩

theorem teeth_shrink {a γ : ℝ} (hg : 0 < γ) (hga : γ < a) (off x : ℝ) (m : ℕ) :
    |(teeth a off (a-γ) m).run x-(teeth a off a m).run x| ≤ m*(γ/a) := by
  have ha := lt_trans hg hga
  have hr := sub_pos.mpr hga
  induction m with
  | zero => simp [teeth]
  | succ n ih =>
    simp only [teeth,HingeSum.run_plus,toothSpline_run hr,toothSpline_run ha]
    rw [show (teeth a off (a-γ) n).run x+tooth (edge a n+off) (a-γ) x-
      ((teeth a off a n).run x+tooth (edge a n+off) a x) =
      ((teeth a off (a-γ) n).run x-(teeth a off a n).run x)+
      (tooth (edge a n+off) (a-γ) x-tooth (edge a n+off) a x) by ring]
    have ht := tooth_shrink hg hga (edge a n+off) x
    exact (abs_add_le _ _).trans (by push_cast; linarith [ih,ht])

end CW2
