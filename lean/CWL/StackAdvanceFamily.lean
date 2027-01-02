import CWL.FamilyExtend
import CWL.StageAdvance
import CWL.GatedGood
import CWL.BudgetCount

/-! Geometric stack → next trace-family stage, with point exceptions. -/
noncomputable section
namespace CWL
open Set CW4

/-- Every actual one-layer stack and finite exceptional-state set extends
the common retained trace once its push and event counts are bounded. -/
theorem extend_with_stack {W : ℕ → Row 2} {j C : ℕ}
    (F : TraceFamily W j C)
    (S : TraceStack (layerState W (j+1)) (spanUnion (erasedInputs F.lost j)) 0 1)
    (hO : S.original = F.retained j)
    (P : Finset (Vec 2))
    (hCount : S.spans.length+P.card ≤ C*(j+1)^2) :
    ∃ T : TraceFamily W (j+1) C,
      T.retained (j+1) = S.domain ∧
      (∀ k ≤ j, T.retained k = F.retained k) ∧
      (∀ x, traceGood T x → traceGood F x ∧ layerState W (j+1) x ∉ P) := by
  have H := stack_to_Prune W j (spanUnion (erasedInputs F.lost j)) S P
  rw [hO] at H
  obtain ⟨Q,hQ,hAvoid⟩ := H
  let T := F.extend S.domain Q (hQ.trans hCount)
  refine ⟨T,extend_latest_retained ..,fun k hk => extend_previous_retained hk ..,?_⟩
  intro x hx
  have hxD := traceGood_retained T (j+1) le_rfl hx
  dsimp only [T] at hxD
  rw [extend_latest_retained] at hxD
  have hxBad := hx.2
  change x ∉ spanUnion (erasedInputs (F.extend S.domain Q (hQ.trans hCount)).lost (j+1)) at hxBad
  rw [extend_latest_bad] at hxBad
  refine ⟨⟨hx.1,fun h => hxBad (Or.inl h)⟩,?_⟩
  exact hAvoid x hxD (fun h => hxBad (Or.inl h)) (fun h => hxBad (Or.inr h))

#print axioms extend_with_stack
end CWL
