import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Nat

namespace CWL

/-- Generous absolute capacity for each stage: at most four primitive
pushes per old maximal edge (allowing a constant-gap connector), and all endpoint / supporting line crossing /
point label / old gate-cut exceptional states. -/
theorem stage_quadratic_budget (j m n e pushes events : ℕ)
    (hm : m ≤ 2*j+1) (hn : n ≤ 2*j+3)
    (he : e ≤ m^2+1) (hp : pushes ≤ 4*e)
    (hev : events ≤ n^2 + n + 2 + 2*m + m^2 + e) :
    pushes + events ≤ 100*(j+1)^2 := by
  have hm2 : m^2 ≤ (2*j+1)^2 := Nat.pow_le_pow_left hm _
  have hn2 : n^2 ≤ (2*j+3)^2 := Nat.pow_le_pow_left hn _
  have he' : e ≤ (2*j+1)^2+1 := by omega
  have h₁ : pushes + events ≤
      5*((2*j+1)^2+1) + (2*j+3)^2 + (2*j+3) + 2 + 2*(2*j+1) + (2*j+1)^2 := by omega
  apply h₁.trans
  have hpoly : 5*((2*j+1)^2+1) + (2*j+3)^2 + (2*j+3) + 2 + 2*(2*j+1) + (2*j+1)^2 =
      28*j^2+42*j+27 := by ring
  rw [hpoly]
  nlinarith

end CWL
