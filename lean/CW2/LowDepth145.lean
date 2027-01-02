import CW2.LowDepth

noncomputable section
namespace CW2.LowDepth
open Dyadic
/-- Exact shear for small positive depth: no approximation or model restriction. -/
theorem small_depth145 {f : ℝ → ℝ} (hf : InBall f) (L : ℕ) (hL : 0<L) (hsmall : L<11000) :
    ∃ p : HingeSum, (∀ x ∈ interval, |p.run x-f x| ≤ (142866777:ℝ) / (L:ℝ)^4) ∧
      ∀ α : ℝ, 0<α → α<1 → Compiles α L (shearY p.run) := by
  have hLp : (0:ℝ) < L := by exact_mod_cast hL
  by_cases hw : 4≤L
  · let m := L/2-1
    have hm : 0<m := by dsimp [m]; omega
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hd : 2*(m+1) ≤ L := by dsimp [m]; omega
    have hrough : (L:ℝ) ≤ 5*m := by exact_mod_cast (show L≤5*m by dsimp [m]; omega)
    have hlc : (L:ℝ) ≤ 11000 := by exact_mod_cast (show L≤11000 by omega)
    refine ⟨uniformWord f m,?_,?_⟩
    · intro x hx
      apply (uniformWord_error hf m hm hx).trans
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      by_cases hbig : 9≤L
      · have hratio : (L:ℝ)≤3*m := by exact_mod_cast (show L≤3*m by dsimp [m]; omega)
        have hsq : (L:ℝ)^2 ≤ (3*(m:ℝ))^2 := by gcongr
        have hsL : (L:ℝ)^2 ≤ (11000:ℝ)^2 := by gcongr
        have hprod := mul_le_mul hsq hsL (sq_nonneg _) (sq_nonneg _)
        nlinarith [sq_nonneg (m:ℝ)]
      · have hL8 : (L:ℝ)≤8 := by exact_mod_cast (show L≤8 by omega)
        have hm1 : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
        have hpow : (L:ℝ)^4≤(8:ℝ)^4 := by gcongr
        have hm2 : (1:ℝ)^2≤(m:ℝ)^2 := by gcongr
        nlinarith
    · intro α hα hα'
      obtain hc := compiles_shearY hα hα' (uniformWord f m)
      intro K hK
      obtain ⟨N,hN,e⟩ := hc K hK
      exact ⟨N,hN.trans (by simpa using hd), e⟩
  · let z : HingeSum := ⟨0,0,[]⟩
    refine ⟨z,?_,?_⟩
    · intro x hx
      have hB := (hf.2 x hx).1
      have h₃ : (L:ℝ) ≤ 3 := by exact_mod_cast (show L≤3 by omega)
      have hpow : (L:ℝ)^4 ≤ (3:ℝ)^4 := by gcongr
      have hC : (1:ℝ) ≤ (142866777)/(L:ℝ)^4 :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      simpa [z,HingeSum.run,hingeTerms] using hB.trans hC
    · intro α hα hα' K hK
      obtain ⟨N,hd,e⟩ := compiles_shearY hα hα' z K hK
      exact ⟨N,hd.trans (by simp [z]),e⟩
end CW2.LowDepth
