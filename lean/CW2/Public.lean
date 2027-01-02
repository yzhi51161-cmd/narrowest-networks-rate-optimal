import CW2.GroupedStandardShear105
import CW2.GroupedScaleTarget105
import CW2.LowDepth105
import CW2.PlaneToScalar
import CW2.PiecewiseAffine

noncomputable section
namespace CW2

/-- With precision to spare for taking a scalar slice. The target finite hinge word is
chosen before the activation slope and before the compact set or tolerance. -/
theorem approximation_witness {f : ℝ→ℝ} (hf : Dyadic.InBall f) (L : ℕ) (hL : 1≤L) :
    ∃ p : HingeSum, (∀ x∈Dyadic.interval, |p.run x-f x|≤(105156171:ℝ)/(L:ℝ)^4) ∧
      ∀ α : ℝ, 0<α → α<1 → ApproximatesShear α L p.run := by
  by_cases hhi : 9600≤L
  · let R := GroupDepth.chooseScale105 L
    refine ⟨Physical.standardTarget f R (GroupDepth.chooseRows105 L-1),Physical.matched_standard_error105 hf L hhi,?_⟩
    intro α ha hb
    have hr := GroupDepth.rows_bounds105 hhi
    have hm : (GroupDepth.chooseRows105 L-1)+1≤2^(R+7) := by dsimp [R]; omega
    have net := grouped_standard_shear105 f R (GroupDepth.chooseRows105 L-1) (R+7) hm (by omega) le_rfl ha hb
    intro K hK hdom δ hδ
    obtain ⟨N,hd,he⟩ := net K hK hdom δ hδ
    exact ⟨N,hd.trans (Physical.matched_standard_cost105 L hhi),he⟩
  · obtain ⟨p,he,hp⟩ := LowDepth.small_depth105 hf L hL (lt_of_not_ge hhi)
    exact ⟨p,he,fun α ha hb => approxShear_of_compiles (hp α ha hb)⟩

/-- Part (2), with the same absolute constant as part (1). This controls the Euclidean norm,
not just coordinate errors; the finite-breakpoint affine witness is explicit. -/
theorem theorem_two {f : ℝ→ℝ} (hf : Dyadic.InBall f) (L : ℕ) (hL : 1≤L) :
    ∃ P : ℝ→ℝ, ContinuousPiecewiseAffine P ∧
      (∀ x∈Dyadic.interval, |P x-f x|≤(105200000:ℝ)/(L:ℝ)^4) ∧
      ∀ α : ℝ, 0<α → α<1 → ∀ K : Set Point, IsCompact K →
        (∀ z∈K, z.1∈Dyadic.interval) → ∀ δ : ℝ, 0<δ →
        ∃ Φ : Net, Φ.depth≤L ∧ ∀ z∈K, planeError (Φ.eval α z) (z.1,z.2+P z.1)<δ := by
  obtain ⟨p,he,hn⟩ := approximation_witness hf L hL
  refine ⟨p.run,p.piecewiseAffine,?_,hn⟩
  intro x hx
  exact (he x hx).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

/-- Part (1): one real input, one affine output, two units per hidden layer, one fixed slope. -/
theorem theorem_one (α : ℝ) (ha : 0<α) (hb : α<1) {f : ℝ→ℝ} (hf : Dyadic.InBall f)
    (L : ℕ) (hL : 1≤L) :
    ∃ φ : ScalarNet, φ.depth≤L ∧ ∀ x∈Dyadic.interval,
      |φ.eval α x-f x|≤(105200000:ℝ)/(L:ℝ)^4 := by
  obtain ⟨p,he,hn⟩ := approximation_witness hf L hL
  have hLp : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  apply scalar_of_plane he _ (hn α ha hb)
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

/-- Both conclusions with one absolute positive constant, independent of f, depth, slope, compact and tolerance. -/
theorem main_explicit : ∀ (f : ℝ→ℝ), Dyadic.InBall f → ∀ L : ℕ, 1≤L →
    (∀ α : ℝ, 0<α → α<1 → ∃ φ : ScalarNet, φ.depth≤L ∧
       ∀ x∈Dyadic.interval, |φ.eval α x-f x|≤(105200000:ℝ)/(L:ℝ)^4) ∧
    (∃ P : ℝ→ℝ, ContinuousPiecewiseAffine P ∧
       (∀ x∈Dyadic.interval, |P x-f x|≤(105200000:ℝ)/(L:ℝ)^4) ∧
       ∀ α : ℝ, 0<α → α<1 → ∀ K : Set Point, IsCompact K →
         (∀ z∈K, z.1∈Dyadic.interval) → ∀ δ : ℝ, 0<δ →
         ∃ Φ : Net, Φ.depth≤L ∧ ∀ z∈K, planeError (Φ.eval α z) (z.1,z.2+P z.1)<δ) := by
  intro f hf L hL
  exact ⟨fun α ha hb => theorem_one α ha hb hf L hL,theorem_two hf L hL⟩

/-- Compatibility with downstream statements. -/
theorem main : ∃ C : ℝ, 0<C ∧ ∀ (f : ℝ→ℝ), Dyadic.InBall f → ∀ L : ℕ, 1≤L →
    (∀ α : ℝ, 0<α → α<1 → ∃ φ : ScalarNet, φ.depth≤L ∧
       ∀ x∈Dyadic.interval, |φ.eval α x-f x|≤C/(L:ℝ)^4) ∧
    (∃ P : ℝ→ℝ, ContinuousPiecewiseAffine P ∧
       (∀ x∈Dyadic.interval, |P x-f x|≤C/(L:ℝ)^4) ∧
       ∀ α : ℝ, 0<α → α<1 → ∀ K : Set Point, IsCompact K →
         (∀ z∈K, z.1∈Dyadic.interval) → ∀ δ : ℝ, 0<δ →
         ∃ Φ : Net, Φ.depth≤L ∧ ∀ z∈K, planeError (Φ.eval α z) (z.1,z.2+P z.1)<δ) :=
  ⟨105200000,by norm_num,main_explicit⟩

end CW2
