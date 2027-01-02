import CW3.Approx

/-! Final conversion from address/phase estimates to scalar output error. -/
noncomputable section
namespace CW3.Finish
open Set
open CW3.Approx

theorem abs_sum3_le (a b c : ℝ) : |a+b+c| ≤ |a|+|b|+|c| :=
  (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)

theorem abs_sum4_le (a b c d : ℝ) : |a+b+c+d| ≤ |a|+|b|+|c|+|d| :=
  (abs_add_le _ _).trans (add_le_add_right (abs_sum3_le _ _ _) _)

/-- Good cell: the restored phase is exactly the undistorted mesh coordinate. -/
theorem good {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {x y n r q S E : ℝ}
    (hx : x ∈ CW4.seg) (hy : y ∈ CW4.seg) (hE : 0 ≤ E)
    (hphase : r/n=y) (hxy : |y-x| ≤ 2*(E/10000))
    (hQ : |q-S| ≤ E/10000) (hS : |S-lift f y| ≤ 3*E/8) :
    |q-2*r/n-f x| ≤ E/2 := by
  have hL := (unit_lipschitz hf hx hy).trans hxy
  have he : q-2*r/n-f x=(q-S)+(S-lift f y)+(f y-f x) := by
    rw [mul_div_assoc, hphase]; unfold lift; ring
  rw [he]
  have h := abs_sum3_le (q-S) (S-lift f y) (f y-f x)
  linarith

/-- Bridge: no correctness of the bit word is needed after the dead-zone reset. -/
theorem bridge {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {x j n r q b E : ℝ}
    (hx : x ∈ CW4.seg) (hj : j/n ∈ CW4.seg) (hn : 0 < n) (hE : 0≤E)
    (hxy : |j/n-x| ≤ 2*(E/10000))
    (hQ : |q-b| ≤ 2*(E/10000)) (hb : |b-lift f (j/n)| ≤ E/4)
    (hr : |r-j| ≤ 2*(2*n)*(E/10000)) :
    |q-2*r/n-f x| ≤ E/2 := by
  have hL := (unit_lipschitz hf hx hj).trans hxy
  have hP : |2*(r-j)/n| ≤ 8*(E/10000) := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hn]
    apply (div_le_iff₀ hn).mpr
    linarith
  have he : q-2*r/n-f x=(q-b)+(b-lift f (j/n)) + (f (j/n)-f x) + -(2*(r-j)/n) := by
    unfold lift; ring
  rw [he]
  have h := abs_sum4_le (q-b) (b-lift f (j/n)) (f (j/n)-f x) (-(2*(r-j)/n))
  rw [abs_neg] at h
  linarith

/-- Asymmetric allocation for the case L ≥ 720. -/
theorem allocation (L : ℕ) (hL : 720 ≤ L) :
    60 ≤ L/12 ∧ 30 ≤ L/24 ∧ 6*(L/12)+12*(L/24) ≤ L ∧
        L ≤ 13*(L/12) ∧ L ≤ 25*(L/24) := by omega

theorem highRate {L n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hL : 0 < L)
    (ha : L ≤ 13*n) (hb : L ≤ 25*m) :
    eta (n*m)/2 ≤ 70000/(L:ℝ)^4 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have he : (L:ℝ) ≤ 13*(n:ℝ) := by exact_mod_cast ha
  have hf : (L:ℝ) ≤ 25*(m:ℝ) := by exact_mod_cast hb
  have hbin := mul_le_mul he hf hL'.le (by positivity)
  have hp := pow_le_pow_left₀ (mul_nonneg hL'.le hL'.le) hbin 2
  unfold eta CW3.Approx.h
  push_cast
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (m:ℝ))]

theorem lowRate {L : ℕ} (hL : 0 < L) (h : L < 720) :
    1/(8*(L:ℝ)^2) ≤ 70000/(L:ℝ)^4 := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have he : (L:ℝ) ≤ 720 := by exact_mod_cast h.le
  have hp := pow_le_pow_left₀ hL'.le he 2
  have ht : (L:ℝ)^2 ≤ 8*70000 := by norm_num at hp ⊢; linarith
  calc 1/(8*(L:ℝ)^2) = (L:ℝ)^2/(8*(L:ℝ)^4) := by field_simp <;> ring
       _ ≤ (8*70000)/(8*(L:ℝ)^4) := by gcongr
       _ = _ := by ring

end CW3.Finish
