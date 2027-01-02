import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

noncomputable section
namespace CW2.GroupDepth

def chooseScale (L : ℕ) := (L/1146).log2
def chooseRows (L : ℕ) := (L-764*2^(chooseScale L))/26

theorem choose_bounds {L : ℕ} (hL : 11000≤L) :
    1146*2^(chooseScale L)≤L ∧ L<2292*2^(chooseScale L) := by
  let q := L/1146
  have hq : q≠0 := by dsimp [q]; omega
  have hq₁ := Nat.log2_self_le hq
  have hq₂ := (Nat.log2_lt hq).mp (show q.log2 < q.log2+1 by omega)
  rw [pow_succ] at hq₂
  change 1146*2^q.log2≤L ∧ L<2292*2^q.log2
  dsimp [q] at *
  omega

theorem rows_bounds {L : ℕ} (hL : 11000≤L) :
    140≤chooseRows L ∧ chooseRows L<2^(chooseScale L+6) ∧
    26*chooseRows L+764*2^(chooseScale L)≤L ∧
    L≤26*chooseRows L+764*2^(chooseScale L)+25 := by
  have h := choose_bounds hL
  have hp : 0<(2:ℕ)^(chooseScale L) := by positivity
  unfold chooseRows
  rw [pow_add]
  norm_num
  omega

theorem mesh_lower {L : ℕ} (hL : 11000≤L) {D : ℝ}
    (hD : (4:ℝ)*(chooseRows L:ℕ)*(2:ℝ)^chooseScale L≤D) :
    (L:ℝ)^2 ≤ 22510*D := by
  let a : ℝ := (2:ℝ)^chooseScale L
  let n : ℝ := chooseRows L
  have ha : 1≤a := by dsimp [a]; exact one_le_pow₀ (by norm_num)
  have hl : 1146*a≤(L:ℝ) := by dsimp [a]; exact_mod_cast (choose_bounds hL).1
  have hh : (L:ℝ)≤2292*a := by dsimp [a]; exact_mod_cast (choose_bounds hL).2.le
  have hr : (L:ℝ)≤26*n+764*a+25 := by dsimp [n,a]; exact_mod_cast (rows_bounds hL).2.2.2
  have hn : 140≤n := by dsimp [n]; exact_mod_cast (rows_bounds hL).1
  have hq : (L:ℝ)^2 ≤ 3438*a*((L:ℝ)-764*a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
  have h₁ : 3438*a*((L:ℝ)-764*a) ≤ 90040*n*a := by
    have hlin : 3438*((L:ℝ)-764*a)≤90040*n := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlin (show 0≤a by linarith)]
  have h₂ : 90040*n*a≤22510*D := by
    change 4*n*a≤D at hD
    linarith
  exact hq.trans (h₁.trans h₂)

theorem budget_error {L : ℕ} {D : ℝ} (hL : 11000≤L) (hD : 0<D)
    (hmesh : (4:ℝ)*(chooseRows L:ℕ)*(2:ℝ)^chooseScale L≤D) :
    (5197/18432:ℝ)*(1/D)^2 ≤ (142866777:ℝ)/(L:ℝ)^4 := by
  have hl : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hm := mesh_lower hL hmesh
  have hs : ((L:ℝ)^2)^2≤(22510*D)^2 := by
    apply pow_le_pow_left₀ (by positivity) hm
  rw [one_div_pow, mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hs]

end CW2.GroupDepth
