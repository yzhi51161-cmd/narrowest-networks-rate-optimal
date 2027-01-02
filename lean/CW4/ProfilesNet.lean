import CW4.Profiles
import CW4.Periodic

/-! Fixed-depth realizations of the three readout registers.
The unspecified extension outside the strip makes composition valid on compact sets. -/
noncomputable section
namespace CW4.Upper

theorem wave_ext {α a : ℝ} (hα : 0 < α) (hα' : α < 1) (ha : 0<a) (ha' : a<1)
    (b : ℝ) (n : ℕ) (hn : 2≤n) :
    ∃ G : ℝ→ℝ, GlobalApprox α 2 (6+2*n) (planeShear G) ∧
      ∀ x, |x| ≤ (2:ℝ)^(n-2) → G x = wave a b x := by
  apply oddBlock_ext α a b hα hα' ha ha' _ (wave_odd ha ha' b) (wave_seedFormula ha ha' b) n hn
  intro x k
  simpa using wave_period a b x (k:ℤ)

theorem roundResid_ext {α ω : ℝ} (hα : 0 < α) (hα' : α < 1) (h0 : 0<ω) (h1 : ω<1/2)
    (n : ℕ) (hn : 2≤n) :
    ∃ G : ℝ→ℝ, GlobalApprox α 2 (6+2*n) (planeShear G) ∧
      ∀ x, |x| ≤ (2:ℝ)^(n-2)-2 → G x = roundResid ω x := by
  obtain ⟨G,hG,hg⟩ := wave_ext hα hα' (a:=1-2*ω) (by linarith) (by linarith) (1/(4*ω)) n hn
  exact ⟨G,hG,fun x hx => hg x (by linarith)⟩

private theorem shifted_global {α : ℝ} {D : ℕ} {G : ℝ → ℝ}
    (hG : GlobalApprox α 2 D (planeShear G)) (a b : ℝ) :
    GlobalApprox α 2 D (planeShear (fun x => b+G (x-a))) := by
  have hh := sand2 hG (aff2 1 0 (-a) 0 1 0) (aff2 1 0 a 0 1 b)
  convert hh using 1
  funext x i; fin_cases i <;> simp [Function.comp_apply,sub_eq_add_neg] <;> ring

private theorem profile_sum {α : ℝ} {D E : ℕ} {G H : ℝ → ℝ}
    (hG : GlobalApprox α 2 D (planeShear G)) (hH : GlobalApprox α 2 E (planeShear H)) :
    GlobalApprox α 2 (D+E) (planeShear (fun x => G x + H x)) := by
  convert hG.comp hH using 1
  funext x i; fin_cases i <;> simp [Function.comp_apply] <;> ring

private theorem abs_shift {x a B : ℝ} (hx : |x|≤B-2) (ha : 0≤a) (ha' : a≤2) : |x-a|≤B := by
  have h := abs_sub x a
  rw [abs_of_nonneg ha] at h
  linarith

theorem readD_ext {α : ℝ} (hα : 0 < α) (hα' : α < 1) (n : ℕ) (hn : 2≤n) :
    ∃ G : ℝ→ℝ, GlobalApprox α 2 (6+2*n) (planeShear G) ∧
      ∀ x, |x| ≤ (2:ℝ)^(n-2)-2 → G x = readD x := by
  obtain ⟨G,hG,hg⟩ := wave_ext hα hα' (a:=1/2) (by norm_num) (by norm_num) 1 n hn
  refine ⟨_,shifted_global hG (1/4) (1/4),fun x hx => ?_⟩
  dsimp only [readD]
  rw [hg _ (abs_shift hx (by norm_num) (by norm_num))]

theorem readPhi_ext {α : ℝ} (hα : 0 < α) (hα' : α < 1) (n : ℕ) (hn : 2≤n) :
    ∃ G : ℝ→ℝ, GlobalApprox α 2 (2*(6+2*n)) (planeShear G) ∧
      ∀ x, |x| ≤ (2:ℝ)^(n-2)-2 → G x = readPhi x := by
  obtain ⟨G,hG,hg⟩ := wave_ext hα hα' (a:=2/5) (by norm_num) (by norm_num) (1/2) n hn
  obtain ⟨H,hH,hh⟩ := wave_ext hα hα' (a:=1/10) (by norm_num) (by norm_num) (-2) n hn
  rw [two_mul]
  refine ⟨_,profile_sum (shifted_global hG (1/5) (1/10)) (shifted_global hH (9/20) 0),fun x hx => ?_⟩
  dsimp only [readPhi]
  rw [hg _ (abs_shift hx (by norm_num) (by norm_num)),hh _ (abs_shift hx (by norm_num) (by norm_num)),zero_add]

end CW4.Upper
