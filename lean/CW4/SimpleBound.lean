import CW4.Explicit

noncomputable section
namespace CW4

/-- A convenient root-free envelope, when a deliberately round coefficient
    is preferable to the tighter general bound. -/
theorem bound_simple {m : ℕ} (hm : 4 ≤ m) {C : ℝ} (hC : 10^9 ≤ C) :
    bound m C ≤ 6*C*((m:ℝ)+3)^4 := by
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  let s := fourthFloor C
  have hs : 177 ≤ s := by
    by_contra! hs
    have hh : (s:ℝ)+1 ≤ 177 := by
      exact_mod_cast (show s+1 ≤ 177 by omega)
    have hpow := pow_le_pow_left₀ (show 0 ≤ (s:ℝ)+1 by positivity) hh 4
    have hnext : C < ((s:ℝ)+1)^4 := (fourthFloor_spec hC1).2.2
    norm_num at hpow hC
    linarith
  have hs' : (177:ℝ) ≤ s := by exact_mod_cast hs
  have hsp : 0 < (s:ℝ) := by linarith
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (424:ℝ)/(s:ℝ) ≤ 424/177 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hs'
  have h2 : (1:ℝ)/(s:ℝ) ≤ 1/177 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hs'
  have hH : ((m:ℝ)+1+424/(s:ℝ))*(1+1/(s:ℝ)) ≤
      (1495/1000:ℝ)*((m:ℝ)+3) := by
    calc
      _ ≤ ((m:ℝ)+1+424/177)*(1+1/177) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by linarith
  have hpow := pow_le_pow_left₀ (show 0 ≤ ((m:ℝ)+1+424/(s:ℝ))*(1+1/(s:ℝ)) by positivity) hH 4
  unfold bound countedBound
  push_cast
  rw [show (22:ℝ)*19+6 = 424 by norm_num]
  change (6/5:ℝ)*C*(((m:ℝ)+1+424/(s:ℝ))*(1+1/(s:ℝ)))^4 ≤ _
  calc
    _ ≤ (6/5:ℝ)*C*((1495/1000:ℝ)*((m:ℝ)+3))^4 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((6/5:ℝ)*(1495/1000)^4)*C*((m:ℝ)+3)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hC0) (by positivity)

#print axioms bound_simple
end CW4
