import CriticalWidthReLU
import CWL.AllWidthTwo
import CWL.SharpWidthTwo

/-!
# Main entry point

* `critical_width`      : leaky ReLU, m != 3: the minimal width already attains L^-4; one neuron less fails; L^-4 is optimal.
* `critical_width_relu` : ReLU networks of width w(m)+1 attain L^-4.
* `relu_one_output`     : scalar ReLU networks attain L^-4 at width 3 and not at width 2.
* `relu_width_two_sharp`: scalar ReLU networks of width at most 2 have error at least c L^-3 / log^2(L+2).
* explicit constants    : `upper_one` (m = 1), `leaky_four`, `leaky_many` (m >= 4), `relu_three`.

The case m = 3 is not covered.
-/
open CW4
namespace CriticalWidth

theorem relu_width_two : ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L →
    ∃ f : ℝ → ℝ, UnitC2 f ∧ ∀ n : Net 0 1 1, BoundWidth 2 n → n.depth ≤ L →
      ∃ x ∈ seg, c/(L:ℝ)^((7:ℝ)/2) ≤ |n.eval (vec1 x) 0 - f x| :=
  CWL.relu_width_two CWL.warren

theorem relu_width_two_sharp : ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L →
    ∃ f : ℝ → ℝ, UnitC2 f ∧ ∀ n : Net 0 1 1, BoundWidth 2 n → n.depth ≤ L →
      ∃ x ∈ seg, c/((L:ℝ)^3*(Real.log (L+2:ℝ))^2) ≤ |n.eval (vec1 x) 0 - f x| :=
  CWL.relu_width_two_sharp CWL.warren

theorem relu_one_output :
    (∀ f : ℝ → ℝ, UnitC2 f → ∀ L : ℕ, 1 ≤ L → ∃ n : Net 0 1 1, ExactWidth 3 n ∧ n.depth ≤ L ∧
      ∀ x ∈ seg, |n.eval (vec1 x) 0 - f x| ≤ (70000:ℝ)/(L:ℝ)^4) ∧
    (∀ C : ℝ, ∃ L : ℕ, 1 ≤ L ∧ ∃ f : ℝ → ℝ, UnitC2 f ∧
      ∀ n : Net 0 1 1, BoundWidth 2 n → n.depth ≤ L →
        ∃ x ∈ seg, C/(L:ℝ)^4 < |n.eval (vec1 x) 0 - f x|) := by
  refine ⟨relu_three, fun C => ?_⟩
  obtain ⟨c,hc,H⟩ := relu_width_two
  obtain ⟨N,hN⟩ := exists_nat_gt ((C/c)^2)
  have hL : (0:ℝ) < ((N+1:ℕ):ℝ) := by exact_mod_cast N.succ_pos
  obtain ⟨f,hf,h⟩ := H (N+1) (by omega)
  refine ⟨N+1, by omega, f, hf, fun n hn hd => ?_⟩
  obtain ⟨x,hx,hh⟩ := h n hn hd
  refine ⟨x,hx,lt_of_lt_of_le ?_ hh⟩
  set y : ℝ := ((N+1:ℕ):ℝ) with hy
  have hs : C/c < y^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.lt_sqrt_of_sq_lt
    have : (N:ℝ) ≤ y := by rw [hy]; push_cast; linarith
    linarith
  have hs' : C < y^((1:ℝ)/2)*c := (div_lt_iff₀ hc).1 hs
  have e : y^4 = y^((7:ℝ)/2)*y^((1:ℝ)/2) := by
    rw [← Real.rpow_add hL, ← Real.rpow_natCast]; norm_num
  have ha : 0 < y^((7:ℝ)/2) := Real.rpow_pos_of_pos hL _
  have hb : 0 < y^((1:ℝ)/2) := Real.rpow_pos_of_pos hL _
  rw [e, div_lt_div_iff₀ (mul_pos ha hb) ha]
  calc C*y^((7:ℝ)/2) < (y^((1:ℝ)/2)*c)*y^((7:ℝ)/2) := mul_lt_mul_of_pos_right hs' ha
    _ = c*(y^((7:ℝ)/2)*y^((1:ℝ)/2)) := by ring

#print axioms critical_width
#print axioms critical_width_relu
#print axioms relu_one_output
#print axioms relu_width_two
#print axioms relu_width_two_sharp
#print axioms upper_one
#print axioms leaky_many
#print axioms leaky_four
#print axioms relu_three
end CriticalWidth
