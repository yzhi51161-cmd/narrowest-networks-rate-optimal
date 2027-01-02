import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace CWL

/-- Differentiation cannot increase total degree. -/
theorem warren_pderiv_degree {P : Type*} [Fintype P]
    (i : P) (p : MvPolynomial P ℝ) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  have h := le_totalDegree ha
  refine le_trans ?_ h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Function.id_def]
  apply Finset.sum_le_sum
  intro j _
  exact Nat.sub_le _ _

/-- The gradient of the even-power penalty is diagonal. -/
theorem warren_penalty_deriv {P : Type*} [Fintype P]
    (i : P) (n : ℕ) :
    pderiv i (∑ j : P, (X j : MvPolynomial P ℝ)^n) =
      C (n : ℝ) * X i^(n-1) := by
  classical
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one]
    simp
  · intro j hj hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · simp

/-- A high even-power perturbation gives triangular leading powers.
The lower-degree equations, not a general Bézout theorem, suffice. -/
theorem warren_gradient_of_degree {P : Type*} [Fintype P]
    (Q : MvPolynomial P ℝ) (e : ℕ) (hdeg : Q.totalDegree < 2*e-1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : P → MvPolynomial P ℝ,
      (∀ i, (r i).totalDegree < 2*e-1) ∧
      ∀ z : P → ℝ,
        (∀ i, eval z (pderiv i (Q - C δ * ∑ j : P, (X j)^(2*e))) = 0) →
        ∀ i, z i^(2*e-1) = eval z (r i) := by
  classical
  have he : 0 < e := by omega
  have hne : δ * ((2*e : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => C ((δ * ((2*e : ℕ) : ℝ))⁻¹) * pderiv i Q, ?_, ?_⟩
  · intro i
    calc
      _ ≤ (C ((δ * ((2*e : ℕ) : ℝ))⁻¹) : MvPolynomial P ℝ).totalDegree +
          (pderiv i Q).totalDegree := totalDegree_mul _ _
      _ ≤ Q.totalDegree := by rw [totalDegree_C, zero_add]; exact warren_pderiv_degree i Q
      _ < 2*e-1 := hdeg
  · intro z hz i
    have hh := hz i
    rw [map_sub, pderiv_C_mul, warren_penalty_deriv] at hh
    simp only [map_sub, map_mul, map_pow, eval_C, eval_X] at hh ⊢
    calc
      z i^(2*e-1) = (δ * ((2*e : ℕ) : ℝ))⁻¹ *
          (δ * (((2*e : ℕ) : ℝ) * z i^(2*e-1))) := by
            field_simp
      _ = _ := by rw [show δ * (((2*e : ℕ) : ℝ) * z i^(2*e-1)) =
            eval z (pderiv i Q) by linarith only [hh]]

/-- A quadratic wall costs exactly two degrees at most. -/
theorem warren_barrier_degree {P I : Type*} [Fintype P] [Fintype I]
    (q : I → MvPolynomial P ℝ) (D : ℕ)
    (hq : ∀ i, (q i).totalDegree ≤ D) (R : ℝ) :
    ((∏ j : I, q j)^2 * (C (R^2) - ∑ j : P, (X j)^2)).totalDegree ≤
      2 * (Fintype.card I * D) + 2 := by
  classical
  have hp : (∏ j : I, q j).totalDegree ≤ Fintype.card I * D := by
    apply (totalDegree_finset_prod _ _).trans
    simpa using (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hq i))
  have hs : (∑ j : P, (X j : MvPolynomial P ℝ)^2).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i hi
    rw [totalDegree_X_pow]
  have hb : (C (R^2) - ∑ j : P, (X j : MvPolynomial P ℝ)^2).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) hs)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hp)) hb)

#print axioms warren_gradient_of_degree
#print axioms warren_barrier_degree
end CWL
