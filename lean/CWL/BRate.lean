import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CWL.BPack

/-- A grid with K=16·H·M⁷ and M⁴≤16L has its inverse-square bump amplitude
bounded below by the exact target exponent, with an explicit positive constant. -/
theorem rate_of_scale (H : ℕ) (hH : 0 < H) (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ L M : ℕ, 0 < L → 0 < M → M^4 ≤ 16*L →
      c / (L : ℝ)^((7:ℝ)/2) ≤ a / ((16*H*M^7 : ℕ) : ℝ)^2 := by
  let E := (16*(H:ℝ))^2 * (16:ℝ)^((7:ℝ)/2)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨a/E, div_pos ha hE, ?_⟩
  intro L M hL hM hML
  have hML' : (M:ℝ)^4 ≤ 16*(L:ℝ) := by exact_mod_cast hML
  have h := Real.rpow_le_rpow (by positivity) hML' (by norm_num : (0:ℝ) ≤ 7/2)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h
  have hleft : ((M:ℝ)^4)^((7:ℝ)/2) = (M:ℝ)^14 := by
    rw [← Real.rpow_natCast (M:ℝ) 4, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hleft] at h
  rw [div_div]
  apply div_le_div_of_nonneg_left ha.le (by positivity)
  push_cast
  dsimp only [E]
  calc
    (16 * ↑H * (M:ℝ)^7)^2 = (16*↑H)^2 * (M:ℝ)^14 := by ring
    _ ≤ (16*↑H)^2 * (16 ^ ((7:ℝ)/2) * (L:ℝ)^((7:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

#print axioms rate_of_scale
end CWL.BPack
