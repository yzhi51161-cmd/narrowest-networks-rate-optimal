import CW2.Teeth

noncomputable section
namespace CW2

/-- The ramp jumps from zero to v on [c−w,c+w], linearly in between. -/
def ramp (c w v : ℝ) : HingeSum :=
  ⟨0,0,[(c-w,v/(2*w)),(c+w,-(v/(2*w)))]⟩

@[simp] theorem ramp_length (c w v : ℝ) : (ramp c w v).knots.length = 2 := rfl

theorem ramp_left {c w x : ℝ} (v : ℝ) (hw : 0 < w) (hx : x≤c-w) :
    (ramp c w v).run x=0 := by
  simp [ramp,HingeSum.run,hingeTerms,max_eq_right (by linarith : x-(c-w)≤0),
    max_eq_right (by linarith : x-(c+w)≤0)]

theorem ramp_right {c w x : ℝ} (v : ℝ) (hw : 0 < w) (hx : c+w≤x) :
    (ramp c w v).run x=v := by
  simp only [ramp,HingeSum.run,hingeTerms,zero_mul,zero_add,add_zero,
    max_eq_left (by linarith : 0≤x-(c-w)),max_eq_left (by linarith : 0≤x-(c+w))]
  field_simp [hw.ne']; ring

/-- m is the number of *internal* block boundaries: m+1 plateaus, 2m knots. -/
def marker (a w : ℝ) (v : ℕ → ℝ) : ℕ → HingeSum
  | 0 => ⟨v 0,0,[]⟩
  | n+1 => (marker a w v n).plus (ramp (edge a (n+1)) w (v (n+1)-v n))

@[simp] theorem marker_knots (a w : ℝ) (v : ℕ → ℝ) (m : ℕ) :
    (marker a w v m).knots.length = 2*m := by
  induction m with
  | zero => rfl
  | succ n ih => simp [marker,ih,Nat.mul_add]

theorem marker_after {a w : ℝ} (ha : 0 ≤ a) (hw : 0 < w) (v : ℕ → ℝ) (m : ℕ)
    (x : ℝ) (hx : edge a m+w ≤ x) : (marker a w v m).run x = v m := by
  induction m with
  | zero => simp [marker,HingeSum.run,hingeTerms]
  | succ n ih =>
    have he := edge_mono ha (Nat.le_succ n)
    rw [marker,HingeSum.run_plus,ih (by linarith),ramp_right _ hw hx]
    ring

/-- Exact marker value at every point outside the narrow transition bands. -/
theorem marker_on {a w : ℝ} (ha : 0 ≤ a) (hw : 0 < w) (v : ℕ → ℝ) (m j : ℕ)
    (hj : j≤m) (x : ℝ) (hlo : edge a j+w ≤ x) (hhi : x≤edge a (j+1)-w) :
    (marker a w v m).run x = v j := by
  induction m with
  | zero => simpa [show j=0 by omega,marker,HingeSum.run,hingeTerms]
  | succ n ih =>
    by_cases heq : j=n+1
    · subst j; apply marker_after ha hw _ _ _ hlo
    · have hj' : j≤n := by omega
      have hb := edge_mono ha (show j+1≤n+1 by omega)
      rw [marker,HingeSum.run_plus,ramp_left _ hw (by linarith),add_zero,ih hj']

/-- Global, uniform error from shrinking a single radius: gamma/a, not a
bound holding only away from the ends of the support. -/
theorem tooth_shrink {a γ : ℝ} (hg : 0 < γ) (hga : γ < a) (c x : ℝ) :
    |tooth c (a-γ) x-tooth c a x| ≤ γ/a := by
  have ha : 0 < a := lt_trans hg hga
  have hr : 0 < a-γ := sub_pos.mpr hga
  let u := |x-c|
  have hu : 0 ≤ u := abs_nonneg _
  change |max (1-u/(a-γ)) 0-max (1-u/a) 0| ≤ γ/a
  by_cases h0 : a ≤ u
  · have h1 : 1≤u/(a-γ) := (le_div_iff₀ hr).2 (by linarith)
    have h2 : 1≤u/a := (le_div_iff₀ ha).2 (by linarith)
    simp [max_eq_right (by linarith : 1-u/(a-γ) ≤ 0),
      max_eq_right (by linarith : 1-u/a ≤ 0),div_nonneg hg.le ha.le]
  have h2 : u/a≤1 := (div_le_iff₀ ha).2 (by linarith)
  rw [max_eq_left (by linarith : 0 ≤ 1-u/a)]
  by_cases h1 : a-γ ≤ u
  · have h3 : 1≤u/(a-γ) := (le_div_iff₀ hr).2 (by linarith)
    rw [max_eq_right (by linarith : 1-u/(a-γ)≤0),zero_sub,abs_neg,abs_of_nonneg (by linarith)]
    rw [le_div_iff₀ ha]
    field_simp [ha.ne']; nlinarith
  · have h3 : u/(a-γ)≤1 := (div_le_iff₀ hr).2 (by linarith)
    have h4 : u/a≤u/(a-γ) := by
      rw [div_le_div_iff₀ ha hr]; nlinarith [mul_nonneg hu hg.le]
    rw [max_eq_left (by linarith : 0≤1-u/(a-γ)),abs_of_nonpos (by linarith)]
    field_simp [ha.ne',hr.ne']
    nlinarith [mul_nonneg (show 0 ≤ a-γ-u by linarith) hg.le]

end CW2
