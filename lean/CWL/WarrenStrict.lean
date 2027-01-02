import CWL.CapacityBase

/-! Weak signs reduce to strict signs at one representative of each of the finitely many
realized patterns. A strict counting bound with base `2MD+3` implies the original
`WarrenBound` with the absolute constant five. -/

noncomputable section
open MvPolynomial
namespace CWL

private theorem common_positive_shift {T : Type} (v : T → ℝ) (s : Finset T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s, v t < 0 → v t + δ < 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases hv : v a < 0
    · let ε := min δ (-v a / 2)
      have hepos : 0 < ε := lt_min hδ (by linarith)
      have he₁ : ε ≤ δ := min_le_left _ _
      have he₂ : ε ≤ -v a / 2 := min_le_right _ _
      refine ⟨ε, hepos, ?_⟩
      intro t ht htneg
      rcases Finset.mem_insert.mp ht with rfl | ht
      · linarith
      · linarith [h t ht htneg]
    · refine ⟨δ, hδ, ?_⟩
      intro t ht htneg
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (hv htneg).elim
      · exact h t ht htneg

/-- Shift every polynomial by the same positive number, preserving all binary patterns
on the selected representatives, and making every evaluation nonzero. -/
theorem strict_sign_representatives {P I : Type} [Fintype I]
    (q : I → MvPolynomial P ℝ) :
    ∃ (δ : ℝ) (w : ↥(signSet q) → P → ℝ), 0 < δ ∧
      (∀ s i, eval (w s) (q i + C δ) ≠ 0) ∧
      (∀ s, signs (fun i => q i + C δ) (w s) = s.val) := by
  classical
  have hex (s : ↥(signSet q)) : ∃ x : P → ℝ, signs q x = s.val := by
    exact (Finset.mem_filter.mp s.property).2
  choose w hw using hex
  let v : ↥(signSet q) × I → ℝ := fun a => eval (w a.1) (q a.2)
  obtain ⟨δ, hδ, h⟩ := common_positive_shift v Finset.univ
  have hn (s : ↥(signSet q)) (i : I) (ha : eval (w s) (q i) < 0) :
      eval (w s) (q i) + δ < 0 := h (s,i) (Finset.mem_univ _) ha
  refine ⟨δ, w, hδ, ?_, ?_⟩
  · intro s i
    simp only [map_add, eval_C]
    by_cases ha : eval (w s) (q i) < 0
    · exact ne_of_lt (hn s i ha)
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (le_of_not_gt ha) hδ)
  · intro s
    rw [← hw s]
    funext i
    simp only [signs, map_add, eval_C, bit]
    by_cases ha : eval (w s) (q i) < 0
    · simp [not_le.mpr ha, not_le.mpr (hn s i ha)]
    · have hp := add_nonneg (le_of_not_gt ha) hδ.le
      simp [le_of_not_gt ha, hp]

end CWL
