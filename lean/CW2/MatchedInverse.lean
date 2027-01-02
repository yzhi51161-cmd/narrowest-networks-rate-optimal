import CW2.PlanReversible

noncomputable section
namespace CW2.Matched
open CW2.Stability

theorem layerPair_bounded {α ε K δ : ℝ} (f : ℝ→Bend)
    (hA : matrixBudget (bendA α (f 0)) ≤ K ∧ matrixBudget (bendA α (f ε)) ≤ K ∧
      matrixBudget (matrixDifference (bendA α (f ε)) (bendA α (f 0))) ≤ δ)
    (hB : matrixBudget (bendB α (f 0)) ≤ K ∧ matrixBudget (bendB α (f ε)) ≤ K ∧
      matrixBudget (matrixDifference (bendB α (f ε)) (bendB α (f 0))) ≤ δ) :
    (layerPair α ε f).bounded K δ :=
  ⟨hA.1,hA.2.1,hB.1,hB.2.1,hA.2.2,hB.2.2⟩

/-- All matrix budgets for the initial affine and both affine factors of
each corner are uniform. The radii, but not K, depend on the tolerance. -/
theorem plan_matrix_radius {α : ℝ} (ha : 0 < α) (hb : α < 1) (A : ℝ→Affine)
    (fs : List (ℝ→Bend)) (hAc : LinearContinuousAt0 A)
    (hvin : ∀ f∈fs,ContinuousAt (fun t => (f t).vin) 0)
    (hvout : ∀ f∈fs,ContinuousAt (fun t => (f t).vout) 0)
    (hdet : ∀ f∈fs,det2 (f 0).vin (f 0).vout≠0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ > 0, ∃ r : ℝ, 0 < r ∧ ∀ ε, |ε| < r →
      (matrixBudget (A 0) ≤ K ∧ matrixBudget (A ε) ≤ K ∧
        matrixBudget (matrixDifference (A ε) (A 0)) ≤ δ) ∧
      ∀ p∈fs.map (layerPair α ε),p.bounded K δ := by
  classical
  let ls : List (ℝ→Affine) := A::(fs.map (fun f t => bendA α (f t))++fs.map (fun f t => bendB α (f t)))
  let S := ls.toFinset
  have hc : ∀ g∈S,LinearContinuousAt0 (fun t => g t) := by
    intro g hg
    have hg' : g ∈ ls := List.mem_toFinset.mp hg
    rcases List.mem_cons.mp hg' with h|h
    · rw [h]; exact hAc
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
        exact bendA_cont α f (hvin f hf) (hvout f hf) (hdet f hf)
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
        exact bendB_cont ha hb f (hvin f hf) (hvout f hf)
  obtain ⟨K,hK,hKrad⟩ := finite_matrix_radius S (fun t g => g t) hc
  refine ⟨K,hK,fun δ hd => ?_⟩
  obtain ⟨r,hr,hh⟩ := hKrad δ hd
  refine ⟨r,hr,fun ε he => ⟨?_,?_⟩⟩
  · exact hh ε he A (List.mem_toFinset.mpr List.mem_cons_self)
  · intro p hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    apply layerPair_bounded f
    · exact hh ε he (fun t => bendA α (f t))
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨f,hf,rfl⟩))))
    · exact hh ε he (fun t => bendB α (f t))
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨f,hf,rfl⟩))))

theorem dist_vertical_zero (y : ℝ) : dist ((0,y):Point) 0=|y| := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp

set_option maxHeartbeats 1000000 in
/-- The oscillation of the entire matched affine-corner word on a vertical
strip vanishes after dividing by ε. Bounds are uniform over the physical
interval and the strip, including all corner and join points. -/
theorem matched_plan_inverse_error {α D : ℝ} (ha : 0 < α) (hb : α < 1)
    (A : ℝ→Affine) (fs : List (ℝ→Bend)) (G : ℝ→ℝ)
    (hAc : LinearContinuousAt0 A) (hA : (A 0).det≠0)
    (hvin : ∀ f∈fs,ContinuousAt (fun t => (f t).vin) 0)
    (hvout : ∀ f∈fs,ContinuousAt (fun t => (f t).vout) 0)
    (hdet : ∀ f∈fs,det2 (f 0).vin (f 0).vout≠0)
    (hgeo : ∃ r>0, ∀ ε, 0 < ε → ε < r →
      (A ε).det≠0 ∧ ∀ f∈fs,det2 (f ε).vin (f ε).vout≠0)
    (hcenter : ∃ r>0, ∀ ε, 0 < ε → ε < r → ∀ X∈Set.Icc 0 D,
      planEval α (A ε) (fs.map fun f => f ε) (X,ε*G X) =
        planEval α (A 0) (fs.map fun f => f 0) (X,0))
    (hbase : ∀ δ>0, ∃ r>0, ∀ ε, 0 < ε → ε < r → ∀ X∈Set.Icc 0 D,
      matchedBases α δ (fs.map (layerPair α ε)) ((A 0).run (X,0)) ((A ε).run (X,ε*G X))) :
    ∀ M≥0, ∀ τ>0, ∃ r>0, ∀ ε, 0 < ε → ε < r → ∀ X∈Set.Icc 0 D, ∀ y, |y| ≤ M →
      dist (planInv α (A ε) (fs.map fun f => f ε)
          (planEval α (A 0) (fs.map fun f => f 0) (X,ε*y))) (X,ε*(y+G X)) ≤ ε*τ := by
  intro M hM τ hτ
  obtain ⟨rI,L,hrI,hL,hI⟩ := planInv_uniform_lip ha hb A fs hAc hA hvin hvout hdet
  obtain ⟨K,hK,hKrad⟩ := plan_matrix_radius ha hb A fs hAc hvin hvout hdet
  have hK0 : 0 ≤ K := by linarith
  let C := ((K*K)^fs.length+chainError K fs.length)*(K*M)
  have hC : 0 ≤ C := mul_nonneg (add_nonneg (by positivity) (chainError_nonneg hK0 _)) (mul_nonneg hK0 hM)
  let δ := min (1/2) ((τ/L)/(C+1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (div_pos hτ hL) (by linarith))
  have hδ2 : δ ≤ 1/2 := min_le_left _ _
  have hδC : C*δ ≤ τ/L := by
    have h := (le_div_iff₀ (show 0 < C+1 by linarith)).1 (min_le_right (1/2:ℝ) ((τ/L)/(C+1)))
    nlinarith only [h,hδ.le]
  obtain ⟨rC,hrC,hCcoeff⟩ := hKrad δ hδ
  obtain ⟨rB,hrB,hB⟩ := hbase δ hδ
  obtain ⟨rG,hrG,hG⟩ := hgeo
  obtain ⟨rE,hrE,hE⟩ := hcenter
  let r := min rI (min rC (min rB (min rG rE)))
  have hr : 0 < r := lt_min hrI (lt_min hrC (lt_min hrB (lt_min hrG hrE)))
  refine ⟨r,hr,?_⟩
  intro ε he hrε X hX y hy
  have hεI : ε < rI := hrε.trans_le (min_le_left _ _)
  have hεC : ε < rC := (hrε.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hεB : ε < rB := ((hrε.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hεG : ε < rG := (((hrε.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hεE : ε < rE := (((hrε.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨hAi,hcoeff⟩ := hCcoeff ε (by rwa [abs_of_pos he])
  have hbound0 : dist ((linearPart (A 0)).run (0,y)) 0 ≤ K*M := by
    have h := linearPart_dist_zero (A 0) (0,y)
    rw [dist_vertical_zero] at h
    exact h.trans (mul_le_mul hAi.1 hy (abs_nonneg _) hK0)
  have hboundε : dist ((linearPart (A ε)).run (0,y)) 0 ≤ K*M := by
    have h := linearPart_dist_zero (A ε) (0,y)
    rw [dist_vertical_zero] at h
    exact h.trans (mul_le_mul hAi.2.1 hy (abs_nonneg _) hK0)
  have hdiff : dist ((linearPart (A ε)).run (0,y)) ((linearPart (A 0)).run (0,y)) ≤ δ*(K*M) := by
    have h := linearPart_dist_le (A ε) (A 0) (0,y) (0,y)
    rw [dist_self,mul_zero,zero_add,dist_vertical_zero] at h
    have hKM : M ≤ K*M := by nlinarith only [mul_le_mul_of_nonneg_right hK hM]
    exact h.trans ((mul_le_mul hAi.2.2 hy (abs_nonneg _) hδ.le).trans (mul_le_mul_of_nonneg_left hKM hδ.le))
  have hinc := normalized_chain_small ha hb he hδ.le hδ2 hK0 (mul_nonneg hK0 hM)
    (fs.map (layerPair α ε)) ((A 0).run (X,0)) ((A ε).run (X,ε*G X))
    ((linearPart (A 0)).run (0,y)) ((linearPart (A ε)).run (0,y))
    hcoeff (hB ε he hεB X hX) hbound0 hboundε hdiff
  rw [List.length_map,altChain_layerPair,refChain_layerPair] at hinc
  have hinc' : dist (normalizedIncrement (planEval α (A ε) (fs.map fun f => f ε)) ε (X,ε*G X) (0,y))
      (normalizedIncrement (planEval α (A 0) (fs.map fun f => f 0)) ε (X,0) (0,y)) ≤ τ/L := by
    unfold planEval
    rw [normalizedIncrement_comp _ _ he.ne',normalizedIncrement_comp _ _ he.ne',
      normalizedIncrement_affine _ he.ne',normalizedIncrement_affine _ he.ne']
    exact hinc.trans hδC
  obtain ⟨hAe,hde⟩ := hG ε he hεG
  have hdet' : ∀ b∈fs.map (fun f => f ε),det2 b.vin b.vout≠0 := by
    intro b hb'
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb'
    exact hde f hf
  have hInv := matched_inverse_error he hL.le
    (planEval α (A 0) (fs.map fun f => f 0)) (planEval α (A ε) (fs.map fun f => f ε))
    (planInv α (A ε) (fs.map fun f => f ε)) (planInv_left ha hb (A ε) _ hAe hdet')
    (hI ε (by rwa [abs_of_pos he])) (X,0) (X,ε*G X) (0,y) (0,y)
    (hE ε he hεE X hX) hinc'
  have h0 : pAdd (X,0) (pScale ε (0,y))=(X,ε*y) := by apply Prod.ext <;> dsimp [pAdd,pScale] <;> ring
  have h1 : pAdd (X,ε*G X) (pScale ε (0,y))=(X,ε*(y+G X)) := by apply Prod.ext <;> dsimp [pAdd,pScale] <;> ring
  rw [h0,h1,show L*ε*(τ/L)=ε*τ by field_simp [hL.ne'] <;> ring] at hInv
  exact hInv

end CW2.Matched
