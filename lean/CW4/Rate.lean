import CW4.Basic

noncomputable section
namespace CW4
open Set

private theorem nat_le_two_pow_real (n : ℕ) : (n:ℝ) ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hp : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    linarith

/-- Uniform linearly scaled dyadic folding window: the scalar budget n
absorbs the entire logarithmic decoder cost without a logarithmic rate loss. -/
theorem dyadic_budget (C : ℝ) (hC : 0 < C) :
    ∃ k0 : ℕ, 2 ≤ k0 ∧ ∀ n : ℕ, 1 ≤ n →
      (C+1)*(n:ℝ)^4+10 ≤ (2:ℝ)^(4*n+k0-2)-2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (C+13)
  refine ⟨M+2, by omega, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (n:ℝ) ≤ (2:ℝ)^n := nat_le_two_pow_real n
  have hM2 : (M:ℝ) ≤ (2:ℝ)^M := nat_le_two_pow_real M
  have hp : (n:ℝ)^4 ≤ ((2:ℝ)^n)^4 := pow_le_pow_left₀ (by positivity) hn2 _
  have hn4 : 1 ≤ (n:ℝ)^4 := one_le_pow₀ hn1
  have hMpos : 0 ≤ (2:ℝ)^M := by positivity
  rw [show 4*n+(M+2)-2 = n*4+M by omega, pow_add, pow_mul]
  have hmul := mul_le_mul_of_nonneg_right hp hMpos
  have hmul2 := mul_le_mul_of_nonneg_left (show C+13 ≤ (2:ℝ)^M by linarith) (by positivity : 0 ≤ (n:ℝ)^4)
  nlinarith

def LinearBudgetStatement : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ D : ℕ, 0 < D ∧ ∃ E : ℝ, 0 < E ∧
    ∀ α : ℝ, 0 < α → α < 1 →
      ∀ f : Fin m → ℝ → ℝ, (∀ j, UnitC2 (f j)) → ∀ n : ℕ, 1 ≤ n →
        ∃ net : Net α 1 m, ExactWidth m net ∧ net.depth ≤ D*n ∧
          ∀ t ∈ seg, ∀ j, |net.eval (vec1 t) j - f j t| ≤ E / (n:ℝ)^4

theorem rate_of_linear_budget (h : LinearBudgetStatement) : UpperStatement := by
  intro m hm
  obtain ⟨D, hD, E, hE, ha⟩ := h m hm
  let C : ℝ := max E 1 * (2*(D:ℝ))^4
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hmax : 0 < max E 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, by dsimp [C]; positivity, fun α hα hα' f hf L hL => ?_⟩
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0<L by omega)
  by_cases hshort : L < D
  · refine ⟨Net.out (AffineMap.const ℝ (V 1) (0 : V m)),
      by simp [ExactWidth, Net.widths], by simp [Net.depth, Net.widths], ?_⟩
    intro t ht j
    obtain ⟨d, e, he, hd⟩ := hf j
    have hb : |f j t| ≤ 1 := (hd t ht).2.2.1
    have hsmall : (L:ℝ) ≤ 2*(D:ℝ) := by
      have hh : (L:ℝ) < (D:ℝ) := by exact_mod_cast hshort
      linarith
    have hp := pow_le_pow_left₀ hL'.le hsmall 4
    have h1 : 1 ≤ C / (L:ℝ)^4 := by
      apply (le_div_iff₀ (by positivity)).mpr
      dsimp [C]
      have hh := mul_le_mul_of_nonneg_right (le_max_right E 1) (by positivity : 0 ≤ (2*(D:ℝ))^4)
      linarith
    simpa [Net.eval, abs_neg] using hb.trans h1
  · let n := L / D
    have hn : 1 ≤ n := Nat.div_pos (by omega) hD
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    obtain ⟨net, hw, hd, herr⟩ := ha α hα hα' f hf n hn
    have hDn : D*n ≤ L := by simpa [n, Nat.mul_comm] using Nat.div_mul_le_self L D
    have hmod := Nat.lt_mul_div_succ L hD
    have hLbound : L ≤ 2*D*n := by
      have h1 : D ≤ D*n := by simpa using Nat.mul_le_mul_left D hn
      dsimp [n] at h1 ⊢
      nlinarith
    have hLbound' : (L:ℝ) ≤ 2*(D:ℝ)*(n:ℝ) := by exact_mod_cast hLbound
    have hp := pow_le_pow_left₀ hL'.le hLbound' 4
    have he : E / (n:ℝ)^4 ≤ C / (L:ℝ)^4 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      calc
        E * (L:ℝ)^4 ≤ max E 1 * (2*(D:ℝ)*(n:ℝ))^4 :=
          mul_le_mul (le_max_left E 1) hp (by positivity) hmax.le
        _ = C * (n:ℝ)^4 := by dsimp [C]; ring
    exact ⟨net, hw, hd.trans hDn, fun t ht j => (herr t ht j).trans he⟩

end CW4
