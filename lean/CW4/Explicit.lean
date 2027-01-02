import CW4.ExplicitCoreDistance
import CW4.ExplicitRate
import CW4.UniformP

noncomputable section
namespace CW4

/-- Fixed-constant version of the existing common-spline interface.
    CommonSplinePremise and ScalarP themselves are unchanged. -/
def CommonSplinePremiseAt (C : ℝ) : Prop :=
  ∀ f : ℝ→ℝ, UnitC2 f → ∀ L : ℕ, 1≤L →
    ∃ p : ℝ→ℝ, SplineOn p ∧ (∀ x∈seg, |p x-f x| ≤ C/(L:ℝ)^4) ∧
      ∀ α : ℝ, 0<α → α<1 → ∀ K : Set (V 2), IsCompact K → (∀ x∈K, x 0∈seg) →
        ApproxOn α 2 L K (fun x => vec2 (x 0) (x 1+p (x 0)))

/-- Explicit constant, with s=floor(C^(1/4)):
    (6/5) C ((m+1+424/s)(1+1/s))^4. -/
def bound (m : ℕ) (C : ℝ) : ℝ :=
  countedBound (m+1) 19 6 C

def UpperAt (m : ℕ) (C : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Fin m → ℝ → ℝ,
    (∀ j, UnitC2 (f j)) → ∀ L : ℕ, 1 ≤ L →
    ∃ net : Net α 1 m, ExactWidth m net ∧ net.depth ≤ L ∧
      ∀ t ∈ seg, ∀ j, |net.eval (vec1 t) j - f j t| ≤ C/(L:ℝ)^4

theorem A_explicit_planar (C : ℝ) (hC : 1 ≤ C)
    (P : ∀ α : ℝ, 0 < α → α < 1 → ScalarP C α) :
    ∀ m : ℕ, 4 ≤ m → UpperAt m (bound m C) := by
  intro m hm α ha hb f hf L hL
  exact rate_from_count hC (by omega : 0 < m+1) hf
    (Upper.explicit_build_distance hC (P α ha hb) ha hb hm f hf) L hL

theorem A_explicit (C : ℝ) (hC : 1 ≤ C) (P : CommonSplinePremiseAt C) :
    ∀ m : ℕ, 4 ≤ m → UpperAt m (bound m C) := by
  apply A_explicit_planar C hC
  intro α ha hb f hf L hL
  obtain ⟨p,hp,he,hnet⟩ := P f hf L hL
  exact ⟨p,hp,he,hnet α ha hb⟩

theorem bound_pos (m : ℕ) {C : ℝ} (hC : 1 ≤ C) : 0 < bound m C := by
  have hs := (fourthFloor_spec hC).1
  have hs' : 0 < (fourthFloor C : ℝ) := by exact_mod_cast (show 0 < fourthFloor C by omega)
  have hC' : 0 < C := by linarith
  unfold bound countedBound
  positivity

theorem A_from_explicit (P : PlanarPremise) : UpperStatement := by
  obtain ⟨C,hC,hP⟩ := P
  let C' := max C 1
  have hC' : 1 ≤ C' := le_max_right _ _
  have HP : ∀ α : ℝ, 0 < α → α < 1 → ScalarP C' α := by
    intro α ha hb f hf L hL
    obtain ⟨p,hp,he,hnet⟩ := hP α ha hb f hf L hL
    refine ⟨p,hp,?_,hnet⟩
    intro x hx
    exact (he x hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  intro m hm
  exact ⟨bound m C',bound_pos m hC',A_explicit_planar C' hC' HP m hm⟩

theorem bound_four_large : bound 4 (10^13) ≤ 11310200686680159 := by
  rw [bound, countedBound, fourthFloor_large]
  norm_num

theorem bound_four_small : bound 4 (2*10^10) ≤ 78505265945503 := by
  rw [bound, countedBound, fourthFloor_small]
  norm_num

/-- The third-stage scalar bound is used without weakening the input theorem.
The floor and the final rational comparison are kernel checked. -/
theorem fourthFloor_3e9 : fourthFloor 3000000000 = 234 :=
  fourthFloor_eq (by norm_num) (by norm_num) (by norm_num)

theorem bound_four_3e9 : bound 4 3000000000 ≤ 10394379190460 := by
  rw [bound,countedBound,fourthFloor_3e9]
  norm_num

theorem bound_four_3e9_sharp : bound 4 3000000000 ≤ 7884975692007 := by
  rw [bound,countedBound,fourthFloor_3e9]
  norm_num

theorem UpperAt.mono {m : ℕ} {C D : ℝ} (h : UpperAt m C) (hle : C ≤ D) :
    UpperAt m D := by
  intro α ha hb f hf L hL
  obtain ⟨net,hw,hd,he⟩ := h α ha hb f hf L hL
  exact ⟨net,hw,hd,fun t ht j => (he t ht j).trans
    (div_le_div_of_nonneg_right hle (by positivity))⟩

theorem A_four_large (P : CommonSplinePremiseAt (10^13)) :
    UpperAt 4 (11310200686680159:ℝ) :=
  (A_explicit (10^13) (by norm_num) P 4 (by omega)).mono bound_four_large

theorem A_four_small (P : CommonSplinePremiseAt (2*10^10)) :
    UpperAt 4 (78505265945503:ℝ) :=
  (A_explicit (2*10^10) (by norm_num) P 4 (by omega)).mono bound_four_small

theorem A_four_3e9 (P : CommonSplinePremiseAt 3000000000) :
    UpperAt 4 (10394379190460:ℝ) :=
  (A_explicit 3000000000 (by norm_num) P 4 (by omega)).mono bound_four_3e9

theorem A_four_3e9_sharp (P : CommonSplinePremiseAt 3000000000) :
    UpperAt 4 (7884975692007:ℝ) :=
  (A_explicit 3000000000 (by norm_num) P 4 (by omega)).mono bound_four_3e9_sharp

end CW4
