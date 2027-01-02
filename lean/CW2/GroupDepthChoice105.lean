import CW2.GroupDepthChoice
import CW2.GroupDepth105

noncomputable section
namespace CW2.GroupDepth

def chooseScale105 (L : ℕ) := (L/1170).log2
def chooseRows105 (L : ℕ) := (L-780*2^(chooseScale105 L)+20)/22

theorem choose_bounds105 {L : ℕ} (hL : 9600 ≤ L) :
    1170*2^(chooseScale105 L) ≤ L ∧ L < 2340*2^(chooseScale105 L) := by
  let q := L/1170
  have hq : q≠0 := by dsimp [q]; omega
  have hq₁ := Nat.log2_self_le hq
  have hq₂ := (Nat.log2_lt hq).mp (show q.log2 < q.log2+1 by omega)
  rw [pow_succ] at hq₂
  change 1170*2^q.log2 ≤ L ∧ L < 2340*2^q.log2
  dsimp [q] at *
  omega

theorem rows_bounds105 {L : ℕ} (hL : 9600 ≤ L) :
    146 ≤ chooseRows105 L ∧ chooseRows105 L < 2^(chooseScale105 L+7) ∧
    22*chooseRows105 L-20+780*2^(chooseScale105 L) ≤ L ∧
    L ≤ 22*chooseRows105 L+780*2^(chooseScale105 L)+1 := by
  have h := choose_bounds105 hL
  have hp : 0 < (2:ℕ)^(chooseScale105 L) := by positivity
  unfold chooseRows105
  rw [pow_add]
  norm_num
  omega

theorem mesh_lower105 {L : ℕ} (hL : 9600 ≤ L) {D : ℝ}
    (hD : (4:ℝ)*(chooseRows105 L:ℕ)*(2:ℝ)^chooseScale105 L ≤ D) :
    (L:ℝ)^2 ≤ 19312*D := by
  let a : ℝ := (2:ℝ)^chooseScale105 L
  let n : ℝ := chooseRows105 L
  have ha : 1 ≤ a := by dsimp [a]; exact one_le_pow₀ (by norm_num)
  have hl : 1170*a ≤ (L:ℝ) := by dsimp [a]; exact_mod_cast (choose_bounds105 hL).1
  have hh : (L:ℝ) ≤ 2340*a := by dsimp [a]; exact_mod_cast (choose_bounds105 hL).2.le
  have hr : (L:ℝ) ≤ 22*n+780*a+1 := by dsimp [n,a]; exact_mod_cast (rows_bounds105 hL).2.2.2
  have hn : 146 ≤ n := by dsimp [n]; exact_mod_cast (rows_bounds105 hL).1
  have hq : (L:ℝ)^2 ≤ 3510*a*((L:ℝ)-780*a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
  have h₁ : 3510*a*((L:ℝ)-780*a) ≤ 77248*n*a := by
    have hlin : 3510*((L:ℝ)-780*a) ≤ 77248*n := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlin (show 0 ≤ a by linarith)]
  have h₂ : 77248*n*a ≤ 19312*D := by
    change 4*n*a ≤ D at hD
    linarith
  exact hq.trans (h₁.trans h₂)

theorem budget_error105 {L : ℕ} {D : ℝ} (hL : 9600 ≤ L) (hD : 0 < D)
    (hmesh : (4:ℝ)*(chooseRows105 L:ℕ)*(2:ℝ)^chooseScale105 L ≤ D) :
    (5197/18432:ℝ)*(1/D)^2 ≤ (105156171:ℝ)/(L:ℝ)^4 := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hm := mesh_lower105 hL hmesh
  have hs : ((L:ℝ)^2)^2 ≤ (19312*D)^2 := by
    apply pow_le_pow_left₀ (by positivity) hm
  rw [one_div_pow,mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hs]

end CW2.GroupDepth
