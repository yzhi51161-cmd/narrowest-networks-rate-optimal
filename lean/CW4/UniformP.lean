import CW4.Basic

noncomputable section
namespace CW4

/-- Optional uniform-in-slope reading of (P): the polygon itself can be fixed
before choosing the common leak. The upper bound only needs the weaker fixed-
slope formulation in Basic. -/
def CommonSplinePremise : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ f : ℝ→ℝ, UnitC2 f → ∀ L : ℕ, 1≤L →
    ∃ p : ℝ→ℝ, SplineOn p ∧ (∀ x∈seg, |p x-f x| ≤ C/(L:ℝ)^4) ∧
      ∀ α : ℝ, 0<α → α<1 → ∀ K : Set (V 2), IsCompact K → (∀ x∈K, x 0∈seg) →
        ApproxOn α 2 L K (fun x => vec2 (x 0) (x 1+p (x 0)))

theorem CommonSplinePremise.toPlanar (h : CommonSplinePremise) : PlanarPremise := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun α hα hα' f hf L hL => ?_⟩
  obtain ⟨p,hp,he,hpnet⟩ := h f hf L hL
  exact ⟨p,hp,he,hpnet α hα hα'⟩

end CW4
