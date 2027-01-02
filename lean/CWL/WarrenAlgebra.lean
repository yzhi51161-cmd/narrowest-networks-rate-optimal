import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace CWL

/-- Finite distinct point sets admit polynomial interpolation (no bound on its degree). -/
private theorem finite_point_interpolation {P S : Type} [Fintype S]
    (x : S → P → ℝ) (hinj : Function.Injective x) (a : S → ℝ) :
    ∃ p : MvPolynomial P ℝ, ∀ s, eval (x s) p = a s := by
  classical
  have sep (s t : S) (hst : s ≠ t) : ∃ p : MvPolynomial P ℝ,
      eval (x s) p = 1 ∧ eval (x t) p = 0 := by
    have hh : ∃ i, x s i ≠ x t i := by
      by_contra! he
      exact hst (hinj (funext he))
    obtain ⟨i,hi⟩ := hh
    use C ((x s i - x t i)⁻¹) * (X i - C (x t i))
    simp [sub_ne_zero.mpr hi]
  let F (s t : S) : MvPolynomial P ℝ :=
    if h : s = t then 1 else (sep s t h).choose
  have fdiag (s t : S) : eval (x s) (F s t) = 1 := by
    by_cases h : s = t
    · simp [F,h]
    · simpa [F,h] using (sep s t h).choose_spec.1
  have foff (s t : S) (h : s ≠ t) : eval (x t) (F s t) = 0 := by
    simpa [F,h] using (sep s t h).choose_spec.2
  let δ (s : S) := ∏ t, F s t
  have delta (s t : S) : eval (x t) (δ s) = if s = t then 1 else 0 := by
    simp only [δ, map_prod]
    split_ifs with h
    · subst t
      simp [fdiag]
    · exact Finset.prod_eq_zero (Finset.mem_univ t) (foff s t h)
  refine ⟨∑ s, C (a s) * δ s, fun t => ?_⟩
  simp [map_sum,delta,mul_ite]

/-- If at every point each d-th coordinate power equals a polynomial of total
degree < d, distinct points number at most d^p. This is a finite evaluation-space
argument, not an appeal to a dimension or multiplicity statement about a variety. -/
theorem card_le_of_pure_relations {P S : Type} [Fintype P] [Fintype S]
    (d : ℕ) (x : S → P → ℝ) (hinj : Function.Injective x)
    (r : P → MvPolynomial P ℝ) (hr : ∀ i, (r i).totalDegree < d)
    (hx : ∀ s i, x s i ^ d = eval (x s) (r i)) :
    Fintype.card S ≤ d ^ Fintype.card P := by
  classical
  let E : MvPolynomial P ℝ →+* (S → ℝ) := Pi.ringHom fun s => eval (x s)
  let box (j : P → Fin d) : P →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (j i : ℕ))
  let b (j : P → Fin d) := E (monomial (box j) 1)
  let V := Submodule.span ℝ (Set.range b)
  have step (n : ℕ) : ∀ p : MvPolynomial P ℝ, p.totalDegree = n → E p ∈ V := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp
      have he : E p = ∑ v ∈ p.support, E (monomial v (coeff v p)) := by
        calc
          E p = E (∑ v ∈ p.support, monomial v (coeff v p)) := congrArg E p.as_sum
          _ = _ := map_sum E _ _
      rw [he]
      apply V.sum_mem
      intro v hv
      have hvd : v.degree ≤ n := by
        rw [← hp]
        exact le_totalDegree hv
      by_cases low : ∀ i, v i < d
      · let j (i : P) : Fin d := ⟨v i, low i⟩
        have hb : box j = v := Finsupp.ext (fun _ => rfl)
        have hgen : b j ∈ V := Submodule.subset_span ⟨j,rfl⟩
        convert V.smul_mem (coeff v p) hgen using 1
        ext s
        change eval (x s) (monomial v (coeff v p)) =
          coeff v p * eval (x s) (monomial (box j) 1)
        simp [hb,eval_monomial]
      · push_neg at low
        obtain ⟨i,hi⟩ := low
        let u := v - Finsupp.single i d
        have huv : u + Finsupp.single i d = v :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
        have hus : u.degree + d = v.degree := by
          simpa using congrArg Finsupp.degree huv
        let q := monomial u (coeff v p) * r i
        have hqd : q.totalDegree < n := by
          have h₁ := totalDegree_mul (monomial u (coeff v p)) (r i)
          have h₂ : (monomial u (coeff v p)).totalDegree ≤ u.degree :=
            totalDegree_monomial_le u _
          have h₃ := hr i
          dsimp [q]
          omega
        have eqv : E (monomial v (coeff v p)) = E q := by
          ext s
          change eval (x s) (monomial v (coeff v p)) =
            eval (x s) (monomial u (coeff v p) * r i)
          calc
            _ = eval (x s) (monomial (u + Finsupp.single i d) (coeff v p)) :=
              congrArg (fun a => eval (x s) (monomial a (coeff v p))) huv.symm
            _ = _ := by rw [monomial_add_single]; simp [hx]
        rw [eqv]
        exact ih q.totalDegree hqd q rfl
  have htop : V = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨p,hp⟩ := finite_point_interpolation x hinj a
    have h : E p = a := funext hp
    rw [← h]
    exact step _ p rfl
  have h := finrank_le_of_span_eq_top (R:=ℝ) (v:=b) htop
  simpa [Module.finrank_pi, Fintype.card_fun] using h

#print axioms card_le_of_pure_relations
end CWL
