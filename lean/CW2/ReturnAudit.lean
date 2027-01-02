import CW2.Codebook

namespace CW2.Readout.ReturnAudit
open CW2.Readout

/-- The old loader put a large base at the last address digit and two fixed
bits after it. Here a row address has a single bit. -/
private def addressBit (b : Bool) : Digit := ⟨b,65536,by norm_num⟩
private noncomputable def row (b : Bool) (z : ℝ) :=
  pack [addressBit b, fixed false, fixed true] z
private noncomputable def x : ℝ := -1 - 3/(4*65536)
private noncomputable def y : ℝ := -1 - 1/(2*65536)

/-- Two strict interior points of the first half of a return give an increasing,
not decreasing, two-tent output. It works for every choice of the later bits
because their packed tails have absolute value at most 3/2. -/
theorem return_first_half_increases (z₀ z₁ : ℝ) (h₀ : |z₀| ≤ 3/2) (h₁ : |z₁| ≤ 3/2) :
    let A := run [addressBit false, fixed false]
    ∃ u v : ℝ, row false z₀ < u ∧ u < v ∧ v < (row false z₀ + row true z₁)/2 ∧
      A u = 2 ∧ A v = 4 := by
  dsimp only
  obtain ⟨h₀l,h₀r⟩ := abs_le.mp h₀
  obtain ⟨h₁l,h₁r⟩ := abs_le.mp h₁
  refine ⟨x,y,?_,?_,?_,?_,?_⟩
  all_goals norm_num [row,x,y,run,pack,tent,sign,addressBit,fixed] <;> linarith

end CW2.Readout.ReturnAudit
