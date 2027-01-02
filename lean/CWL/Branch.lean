import CWL.Run
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Linarith

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace CWL

abbrev Coord (N L : ℕ) := Fin (L+1) × Fin N × Option (Fin N)
abbrev Mask (N L : ℕ) := Fin L → Fin N → Bool
abbrev Poly (N L : ℕ) := MvPolynomial (Coord N L) ℝ

def tick (L k : ℕ) : Fin (L+1) := ⟨min k L, by omega⟩
theorem tick_val {L k : ℕ} (h : k ≤ L) : (tick L k).val = k := min_eq_left h

def weights {N L} (w : Coord N L → ℝ) (k : ℕ) : Row N :=
  fun j r => w (tick L k,j,r)

def bit (x : ℝ) : Bool := decide (0 ≤ x)

def maskAt {N L} (B : Mask N L) (k : ℕ) (j : Fin N) : Bool :=
  if hk : k < L then B ⟨k,hk⟩ j else false

def polyAffine {N L} (k : ℕ) (z : Fin N → Poly N L) (j : Fin N) : Poly N L :=
  X (tick L k,j,none) + ∑ r, X (tick L k,j,some r) * z r

def branch {N L} (α : ℝ) (B : Mask N L) (y : Vec N) : ℕ → Fin N → Poly N L
  | 0, j => C (y j)
  | k+1, j =>
    let q := polyAffine k (branch α B y k) j
    if maskAt B k j then q else C α * q

def probe {N L} (α : ℝ) (B : Mask N L) (y : Vec N) (k : ℕ) (j : Fin N) : Poly N L :=
  polyAffine k (branch α B y k) j

theorem polyAffine_degree {N L d} (k : ℕ) (z : Fin N → Poly N L) (j : Fin N)
    (h : ∀ r, (z r).totalDegree ≤ d) : (polyAffine k z j).totalDegree ≤ d+1 := by
  apply (totalDegree_add ..).trans
  apply max_le
  · simp
  · apply totalDegree_finsetSum_le
    intro r _
    apply (totalDegree_mul ..).trans
    simp only [totalDegree_X]
    have := h r
    omega

theorem branch_degree {N L} (α : ℝ) (B : Mask N L) (y : Vec N) (k : ℕ) (j : Fin N) :
    (branch α B y k j).totalDegree ≤ k := by
  induction k generalizing j with
  | zero => simp [branch]
  | succ k ih =>
    simp only [branch]
    split
    · exact polyAffine_degree _ _ _ ih
    · apply (totalDegree_mul ..).trans
      simpa using polyAffine_degree k _ j ih

theorem probe_degree {N L} (α : ℝ) (B : Mask N L) (y : Vec N) (k : ℕ) (j : Fin N) :
    (probe α B y k j).totalDegree ≤ k+1 :=
  polyAffine_degree _ _ _ (branch_degree α B y k)

theorem eval_polyAffine {N L} (w : Coord N L → ℝ) (k) (z : Fin N → Poly N L) (j) :
    eval w (polyAffine k z j) = affineStep (weights w k) (fun r => eval w (z r)) j := by
  simp [polyAffine, affineStep, weights]

theorem rho_bit (α x : ℝ) (hα : α ≤ 1) : (if bit x then x else α*x) = scalarAct α x := by
  by_cases hx : 0 ≤ x
  · simp [bit, hx, scalarAct, max_eq_left (show α*x ≤ x by nlinarith [mul_nonneg (sub_nonneg.mpr hα) hx])]
  · simp [bit, hx, scalarAct, max_eq_right (show x ≤ α*x by nlinarith [mul_nonneg (sub_nonneg.mpr hα) (neg_nonneg.mpr (le_of_not_ge hx))])]

def traceMask {N L} (α : ℝ) (w : Coord N L → ℝ) (y : Vec N) : Mask N L :=
  fun t j => bit (affineStep (weights w t.val) (run α (weights w) y t.val) j)

theorem follow_real {N L} (α : ℝ) (ha : α ≤ 1) (w : Coord N L → ℝ) (y : Vec N)
    (k : ℕ) (hk : k ≤ L) :
    (fun j => eval w (branch α (traceMask α w y) y k j)) = run α (weights w) y k := by
  induction k with
  | zero => ext j; simp [run, branch]
  | succ k ih =>
    have hi := ih (by omega)
    funext j
    simp only [branch, maskAt, show k < L by omega, dif_pos, traceMask, run, coordAct]
    split
    · rename_i h
      rw [eval_polyAffine, hi]
      rw [← rho_bit α _ ha, h]; rfl
    · rename_i h
      rw [map_mul, eval_C, eval_polyAffine, hi]
      rw [← rho_bit α _ ha]; simp [h]

theorem follow_certified {N L} (α : ℝ) (ha : α ≤ 1) (w : Coord N L → ℝ)
    (y : Vec N) (B : Mask N L) (k : ℕ) (hk : k ≤ L)
    (hc : ∀ l < k, ∀ j, maskAt B l j = bit (eval w (probe α B y l j))) :
    (fun j => eval w (branch α B y k j)) = run α (weights w) y k := by
  induction k with
  | zero => ext j; simp [run, branch]
  | succ k ih =>
    have hi := ih (by omega) (fun l hl j => hc l (by omega) j)
    funext j
    rw [branch, run]
    change eval w (if maskAt B k j then probe α B y k j else C α * probe α B y k j) = scalarAct α _
    rw [hc k (by omega)]
    split
    · rename_i h
      have he : eval w (probe α B y k j) = _ := (eval_polyAffine ..).trans (congrArg (fun z => affineStep (weights w k) z j) hi)
      rw [he] at h ⊢; rw [← rho_bit α _ ha, h]; rfl
    · rename_i h
      have he : eval w (probe α B y k j) = _ := (eval_polyAffine ..).trans (congrArg (fun z => affineStep (weights w k) z j) hi)
      rw [map_mul, eval_C, he]; rw [he] at h
      rw [← rho_bit α _ ha]; simp [h]

theorem trace_determines {N L} (α : ℝ) (ha : α ≤ 1) (w w' : Coord N L → ℝ) (y : Vec N)
    (hs : ∀ B : Mask N L, ∀ k ≤ L, ∀ j, bit (eval w (probe α B y k j)) =
       bit (eval w' (probe α B y k j))) (d : ℕ) (hd : d ≤ L) (j : Fin N) :
    bit (affineStep (weights w d) (run α (weights w) y d) j) =
    bit (affineStep (weights w' d) (run α (weights w') y d) j) := by
  let B := traceMask α w y
  have left (k : ℕ) (hk : k ≤ L) (r : Fin N) : eval w (probe α B y k r) =
      affineStep (weights w k) (run α (weights w) y k) r := by
    rw [probe, eval_polyAffine, follow_real α ha _ _ _ hk]
  have cert (k : ℕ) (hk : k < d) (r : Fin N) :
      maskAt B k r = bit (eval w' (probe α B y k r)) := by
    rw [← hs B k (by omega), left k (by omega)]
    simp [maskAt, show k < L by omega, B, traceMask]
  have right : eval w' (probe α B y d j) = _ :=
    (eval_polyAffine ..).trans (congrArg (fun z => affineStep (weights w' d) z j)
      (follow_certified α ha w' y B d hd cert))
  exact (congrArg bit (left d hd j)).symm.trans ((hs B d hd j).trans (congrArg bit right))

end CWL
