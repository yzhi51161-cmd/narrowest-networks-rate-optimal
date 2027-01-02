import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

noncomputable section
open scoped BigOperators
namespace CWL

abbrev Vec (n : ℕ) := Fin n → ℝ
def scalarAct (α x : ℝ) := max x (α*x)
def coordAct (α : ℝ) {n : ℕ} (x : Vec n) : Vec n := fun j => scalarAct α (x j)

abbrev Row (N : ℕ) := Fin N → Option (Fin N) → ℝ
def affineStep {N} (r : Row N) (y : Vec N) (j : Fin N) : ℝ :=
  r j none + ∑ k, r j (some k) * y k

def run {N} (α : ℝ) (W : ℕ → Row N) (y : Vec N) : ℕ → Vec N
  | 0 => y
  | k+1 => coordAct α (affineStep (W k) (run α W y k))

theorem run_shift {N} (α : ℝ) (W : ℕ → Row N) (y : Vec N) (d : ℕ) :
    run α W y (d+1) = run α (fun k => W (k+1)) (coordAct α (affineStep (W 0) y)) d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (fun z => coordAct α (affineStep (W (d+1)) z)) ih

theorem run_congr {N} (α : ℝ) (W W' : ℕ → Row N) (y : Vec N) (d : ℕ)
    (h : ∀ k < d, W k = W' k) : run α W y d = run α W' y d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [run]; rw [h d (by omega), ih (fun k hk => h k (by omega))]

end CWL
