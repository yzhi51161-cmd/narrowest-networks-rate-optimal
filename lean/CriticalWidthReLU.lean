import CriticalWidth
import CW4.ReLUSimulation

/-! Exact-width ReLU achieves the fixed-width optimal rate at width w(m)+1.
    This does not assert that the ReLU width is minimal. -/
noncomputable section
namespace CriticalWidth
open CW4 Set

theorem relu_upper (m : ℕ) (hm : 1 ≤ m) (h3 : m ≠ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Fin m → ℝ → ℝ, (∀ j, UnitC2 (f j)) →
      ∀ L : ℕ, 1 ≤ L → ∃ n : Net 0 1 m, ExactWidth (w m+1) n ∧ n.depth ≤ L ∧
        ∀ t ∈ seg, ∀ j, |n.eval (vec1 t) j - f j t| ≤ C/(L:ℝ)^4 := by
  obtain ⟨C,hC,H⟩ := (critical_width m hm h3).1
  have hw : 1 ≤ w m := by unfold w; split_ifs <;> omega
  let A : ℝ := max C 1 * (2*(w m:ℝ))^4
  have hA : 0 < A := by
    dsimp [A]
    have hw' : (0:ℝ) < (w m:ℝ) := by exact_mod_cast hw
    exact mul_pos (lt_of_lt_of_le hC (le_max_left _ _)) (by positivity)
  refine ⟨A,hA,fun f hf L hL => ?_⟩
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  by_cases hsmall : L < w m
  · let z : Net 0 1 m := .out (AffineMap.const ℝ _ 0)
    refine ⟨z,by simp [z,ExactWidth,Net.widths],by simp [z,Net.depth,Net.widths],?_⟩
    intro t ht j
    obtain ⟨d,e,he,hf'⟩ := hf j
    have hval : |f j t| ≤ 1 := (hf' t ht).2.2.1
    have hle : (L:ℝ) ≤ 2*(w m:ℝ) := by exact_mod_cast (show L ≤ 2*w m by omega)
    have hpow : (L:ℝ)^4 ≤ (2*(w m:ℝ))^4 := pow_le_pow_left₀ hL'.le hle _
    have h1 : (1:ℝ) ≤ A/(L:ℝ)^4 := by
      apply (le_div_iff₀ (by positivity)).2
      dsimp [A]
      calc
        1*(L:ℝ)^4 = (L:ℝ)^4 := one_mul _
        _ ≤ (2*(w m:ℝ))^4 := hpow
        _ ≤ max C 1 * (2*(w m:ℝ))^4 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right C 1)
            (by positivity : 0 ≤ (2*(w m:ℝ))^4)
    simpa [z,Net.eval,abs_neg] using hval.trans h1
  · let k := L / w m
    have hk : 1 ≤ k := Nat.div_pos (by omega) (by omega)
    have hkw : w m*k ≤ L := by
      dsimp [k]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have hL2 : L ≤ 2 * w m * k := by
      have hmod : L % w m < w m := Nat.mod_lt _ (by omega)
      have hdiv := Nat.mod_add_div L (w m)
      change L % w m + w m * k = L at hdiv
      have hwk : w m ≤ w m*k := by simpa using Nat.mul_le_mul_left (w m) hk
      calc
        L ≤ w m*k + w m := by omega
        _ ≤ w m*k+w m*k := Nat.add_le_add_left hwk _
        _ = 2*w m*k := by ring
    obtain ⟨p,hpw,hpd,hp⟩ := H (1/2) (by norm_num) (by norm_num) f hf k hk
    have hK : IsCompact (vec1 '' seg) :=
      isCompact_Icc.image (continuous_pi fun _ => continuous_id)
    obtain ⟨q,hqw,hqd,hq⟩ := p.relu_sim (by norm_num) (by norm_num)
      (fun d hd => (hpw d hd).le) (vec1 '' seg) hK
    refine ⟨q,hqw,?_,?_⟩
    · rw [hqd]; exact (Nat.mul_le_mul_left _ hpd).trans hkw
    · intro t ht j
      rw [hq ⟨t,ht,rfl⟩]
      refine (hp t ht j).trans ?_
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      have hL2' : (L:ℝ) ≤ 2*(w m:ℝ)*(k:ℝ) := by exact_mod_cast hL2
      have hpow := pow_le_pow_left₀ hL'.le hL2' 4
      rw [mul_pow] at hpow
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      dsimp [A]
      calc
        C*(L:ℝ)^4 ≤ C*((2*(w m:ℝ))^4*(k:ℝ)^4) :=
          mul_le_mul_of_nonneg_left hpow hC.le
        _ ≤ max C 1*((2*(w m:ℝ))^4*(k:ℝ)^4) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
        _ = max C 1*(2*(w m:ℝ))^4*(k:ℝ)^4 := by ring

/-- ReLU optimal L⁻⁴ rate at width w(m)+1, with no claim of minimum width. -/
theorem critical_width_relu (m : ℕ) (hm : 1 ≤ m) (h3 : m ≠ 3) :
    (∃ C : ℝ, 0 < C ∧ ∀ f : Fin m → ℝ → ℝ, (∀ j, UnitC2 (f j)) →
      ∀ L : ℕ, 1 ≤ L → ∃ n : Net 0 1 m, ExactWidth (w m+1) n ∧ n.depth ≤ L ∧
        ∀ t ∈ seg, ∀ j, |n.eval (vec1 t) j - f j t| ≤ C/(L:ℝ)^4) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ f : Fin m → ℝ → ℝ, (∀ j, UnitC2 (f j)) ∧ ∀ n : Net 0 1 m,
        BoundWidth (w m+1) n → n.depth ≤ L →
        ∃ t ∈ seg, ∃ j, c/(L:ℝ)^4 ≤ |n.eval (vec1 t) j - f j t|) := by
  refine ⟨relu_upper m hm h3,?_⟩
  obtain ⟨c,hc,H⟩ := rate_lower m hm (w m+1) (by omega)
  exact ⟨c,hc,fun L hL => H 0 (by norm_num) (by norm_num) L hL⟩

#print axioms CW4.Net.relu_sim
#print axioms relu_upper
#print axioms critical_width_relu
end CriticalWidth
