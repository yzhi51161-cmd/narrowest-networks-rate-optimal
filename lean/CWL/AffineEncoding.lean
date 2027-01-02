import CWL.Run
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Pi

noncomputable section
open scoped BigOperators
namespace CWL

abbrev VecAff (i o : ℕ) := Vec i →ᵃ[ℝ] Vec o

def restrictVec {i N : ℕ} (h : i ≤ N) (y : Vec N) : Vec i :=
  fun j => y (Fin.castLE h j)

def encodeAffine {i o N : ℕ} (hi : i ≤ N) (A : VecAff i o) : Row N :=
  fun j r => if h : j.val < o then
    match r with
    | none => A 0 ⟨j.val,h⟩
    | some k => A.linear (restrictVec hi (Pi.single k (1:ℝ))) ⟨j.val,h⟩
  else 0

theorem encodeAffine_correct {i o N : ℕ} (hi : i ≤ N) (ho : o ≤ N)
    (A : VecAff i o) (y : Vec N) :
    restrictVec ho (affineStep (encodeAffine hi A) y) = A (restrictVec hi y) := by
  classical
  have hs : (∑ k : Fin N, y k • restrictVec hi (Pi.single k (1:ℝ))) = restrictVec hi y := by
    funext j
    simp [Finset.sum_apply, restrictVec, Pi.smul_apply, Pi.single_apply, mul_ite]
  have ha : A (restrictVec hi y) = A.linear (restrictVec hi y) + A 0 := by
    simpa using A.map_vadd (0 : Vec i) (restrictVec hi y)
  funext j
  change (affineStep (encodeAffine hi A) y) (Fin.castLE ho j) = _
  simp only [affineStep, encodeAffine, Fin.coe_castLE, j.isLt, dif_pos, Fin.eta]
  calc
    A 0 j + ∑ k, A.linear (restrictVec hi (Pi.single k (1:ℝ))) j * y k
      = A 0 j + (∑ k, A.linear (y k • restrictVec hi (Pi.single k (1:ℝ)))) j := by
          simp [Finset.sum_apply, mul_comm]
    _ = A (restrictVec hi y) j := by rw [← map_sum, hs, ha]; simp [add_comm]

end CWL
