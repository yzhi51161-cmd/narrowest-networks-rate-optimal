import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

namespace CW3.Analysis

/-- Ties are rounded upwards: the two endpoint errors cannot occur with opposite signs. -/
theorem roundBand (s : ℝ) : (s - 1/2 < (round s : ℝ)) ∧ ((round s : ℝ) ≤ s + 1/2) := by
  rw [round_eq]
  exact ⟨by linarith [Int.lt_floor_add_one (s+1/2)], Int.floor_le _⟩

/-- Rounding samples of a function of normalized second difference at most 1
requires only five symbols. The missing extremal errors follow from half-open ties. -/
theorem roundSecond {x y z : ℝ} (h : |z-2*y+x| ≤ 1) :
    -2 ≤ round z - 2*round y + round x ∧ round z - 2*round y + round x ≤ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hx := roundBand x
  have hy := roundBand y
  have hz := roundBand z
  have h1 : (-3:ℝ) < (round z:ℝ)-2*(round y:ℝ)+(round x:ℝ) := by linarith
  have h2 : (round z:ℝ)-2*(round y:ℝ)+(round x:ℝ) < 3 := by linarith
  have h3 : (-3:ℤ) < round z-2*round y+round x := by exact_mod_cast h1
  have h4 : round z-2*round y+round x < (3:ℤ) := by exact_mod_cast h2
  omega

/-- Interpolation does not amplify endpoint errors in the uniform norm. -/
theorem perturbedChord {A B A' B' u e : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hA : |A-A'| ≤ e) (hB : |B-B'| ≤ e) :
    |((1-u)*A+u*B) - ((1-u)*A'+u*B')| ≤ e := by
  rw [show ((1-u)*A+u*B) - ((1-u)*A'+u*B') = (1-u)*(A-A')+u*(B-B') by ring]
  calc
    _ ≤ |(1-u)*(A-A')| + |u*(B-B')| := abs_add_le .. 
    _ = (1-u)*|A-A'|+u*|B-B'| := by rw [abs_mul, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hu₁), abs_of_nonneg hu₀]
    _ ≤ (1-u)*e+u*e := by gcongr; linarith
    _ = _ := by ring

end CW3.Analysis
