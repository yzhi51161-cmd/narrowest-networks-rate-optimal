import CW4.Basic

/-! Smooth signed witnesses for finite point classification on the unit interval. -/

noncomputable section
namespace CWL
open Set Function
open scoped BigOperators

private def profile : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def sg (s : Bool) : ℝ := if s then 1 else -1

private def center {K : ℕ} (i : Fin K) : ℝ := (i.val : ℝ) + 1 / 2

/-- Two distinct center coordinates have distance at least one. -/
private lemma apart {K : ℕ} {i j : Fin K} (h : j ≠ i) {y : ℝ}
    (hi : |y - center i| ≤ 1 / 4) : 1 / 4 < |y - center j| := by
  by_contra! hj
  have hij : i.val ≠ j.val := fun H => h (Fin.ext H.symm)
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁, hj₂⟩ := abs_le.mp hj
  unfold center at hi₁ hi₂ hj₁ hj₂
  rcases lt_or_gt_of_ne hij with hh | hh
  · have H : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hh
    linarith
  · have H : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hh
    linarith

private def signedSum {K : ℕ} (σ : Fin K → Bool) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Fin K, sg (σ i) * g (y - center i)

private lemma sum_single {K : ℕ} (σ : Fin K → Bool) {g : ℝ → ℝ}
    (hg : ∀ u, 1 / 4 < |u| → g u = 0) {y : ℝ} {i : Fin K}
    (hi : |y - center i| ≤ 1 / 4) :
    signedSum σ g y = sg (σ i) * g (y - center i) := by
  classical
  unfold signedSum
  apply Finset.sum_eq_single i
  · intro j _ hji
    rw [hg _ (apart hji hi), mul_zero]
  · simp

private lemma sum_bound {K : ℕ} (σ : Fin K → Bool) {g : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hm : ∀ u, |g u| ≤ M)
    (hg : ∀ u, 1 / 4 < |u| → g u = 0) (y : ℝ) : |signedSum σ g y| ≤ M := by
  classical
  by_cases H : ∃ i : Fin K, |y - center i| ≤ 1 / 4
  · obtain ⟨i, hi⟩ := H
    rw [sum_single σ hg hi, abs_mul]
    have Hsg : |sg (σ i)| = 1 := by cases h : σ i <;> norm_num [sg]
    simpa [Hsg] using hm (y - center i)
  · have H0 : signedSum σ g y = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hg _ (lt_of_not_ge (fun hi => H ⟨i,hi⟩)), mul_zero]
    simpa [H0] using hM

private lemma sum_diff {K : ℕ} (σ : Fin K → Bool) {g d : ℝ → ℝ}
    (hg : ∀ y, HasDerivAt g (d y) y) (y : ℝ) :
    HasDerivAt (signedSum σ g) (signedSum σ d y) y := by
  unfold signedSum
  apply HasDerivAt.fun_sum
  intro i _
  have h := (hg (y - center i)).comp y ((hasDerivAt_id y).sub_const (center i))
  simpa [Function.comp_def] using h.const_mul (sg (σ i))

private lemma sum_cont {K : ℕ} (σ : Fin K → Bool) {e : ℝ → ℝ} (he : Continuous e) :
    Continuous (signedSum σ e) := by
  unfold signedSum
  exact continuous_finset_sum _ fun i _ =>
    continuous_const.mul (he.comp (continuous_id.sub continuous_const))

/-- A uniform amplitude and disjoint flat-topped sign witnesses on every grid.
The normalized argument `K*x-(i+1/2)` can vary by `1/8` on either side,
so this version works for sampling throughout the central quarter of a cell. -/
theorem bump_plateau : ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, 1 ≤ K → ∀ σ : Fin K → Bool,
    ∃ f : ℝ → ℝ, CW4.UnitC2 f ∧ ∀ (i : Fin K) (x : ℝ),
      |(K : ℝ) * x - ((i.val : ℝ) + 1 / 2)| ≤ 1 / 8 →
      f x = (if σ i then 1 else -1 : ℝ) * (c / (K : ℝ)^2) := by
  let b : ℝ → ℝ := profile
  let d : ℝ → ℝ := deriv b
  let e : ℝ → ℝ := deriv d
  have hb : ContDiff ℝ 2 b := profile.contDiff
  have hd : ContDiff ℝ 1 d := hb.deriv'
  have hedge : Continuous e := hd.continuous_deriv_one
  have hdb (y : ℝ) : HasDerivAt b (d y) y := (hb.differentiable (by norm_num) y).hasDerivAt
  have hed (y : ℝ) : HasDerivAt d (e y) y := (hd.differentiable (by norm_num) y).hasDerivAt
  have htb : HasCompactSupport b := profile.hasCompactSupport
  obtain ⟨D, hD⟩ := htb.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨E, hE⟩ := htb.deriv.deriv.exists_bound_of_continuous hedge
  let M : ℝ := max 1 (max D E)
  have hM : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hD' (y : ℝ) : |d y| ≤ M :=
    (hD y).trans <| (le_max_left _ _).trans (le_max_right _ _)
  have hE' (y : ℝ) : |e y| ≤ M :=
    (hE y).trans <| (le_max_right _ _).trans (le_max_right _ _)
  have hb' (y : ℝ) : |b y| ≤ M := by
    rw [abs_of_nonneg (profile.nonneg)]
    exact profile.le_one.trans hM
  have hOut {y : ℝ} (hy : 1 / 4 < |y|) : y ∉ tsupport b := by
    change y ∉ tsupport profile.toFun
    rw [profile.tsupport_eq]
    simpa [Metric.mem_closedBall, Real.dist_eq, profile] using not_le.mpr hy
  have hb0 (y : ℝ) (hy : 1 / 4 < |y|) : b y = 0 :=
    image_eq_zero_of_notMem_tsupport (hOut hy)
  have htd : tsupport d ⊆ tsupport b :=
    closure_minimal (support_deriv_subset (f := b)) (isClosed_tsupport b)
  have hd0 (y : ℝ) (hy : 1 / 4 < |y|) : d y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hy' => hOut hy (htd hy'))
  have he0 (y : ℝ) (hy : 1 / 4 < |y|) : e y = 0 :=
    Function.notMem_support.mp (fun hy' => hOut hy (htd (support_deriv_subset hy')))
  refine ⟨M⁻¹, inv_pos.mpr hMpos, ?_⟩
  intro K hK σ
  let k : ℝ := K
  have hk : 1 ≤ k := by dsimp only [k]; exact_mod_cast hK
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  let a : ℝ := M⁻¹ / k^2
  let u := signedSum σ b
  let v := signedSum σ d
  let w := signedSum σ e
  have du (y : ℝ) : HasDerivAt u (v y) y := sum_diff σ hdb y
  have dv (y : ℝ) : HasDerivAt v (w y) y := sum_diff σ hed y
  have hu (y : ℝ) : |u y| ≤ M := sum_bound σ hMpos.le hb' hb0 y
  have hv (y : ℝ) : |v y| ≤ M := sum_bound σ hMpos.le hD' hd0 y
  have hw (y : ℝ) : |w y| ≤ M := sum_bound σ hMpos.le hE' he0 y
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hscale : a * k * k * M = 1 := by
    dsimp only [a]; field_simp [hkpos.ne', hMpos.ne'] <;> ring
  have hk1 : a * M ≤ 1 := by
    have H : a ≤ a * k := by simpa using mul_le_mul_of_nonneg_left hk ha
    have J : a * k ≤ a * k * k := by
      simpa using mul_le_mul_of_nonneg_left hk (mul_nonneg ha hkpos.le)
    exact (mul_le_mul_of_nonneg_right (H.trans J) hMpos.le).trans hscale.le
  have hk2 : (a * k) * M ≤ 1 := by
    have J : a * k ≤ a * k * k := by
      simpa using mul_le_mul_of_nonneg_left hk (mul_nonneg ha hkpos.le)
    exact (mul_le_mul_of_nonneg_right J hMpos.le).trans hscale.le
  have hlin (x : ℝ) : HasDerivAt (fun t : ℝ => k*t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  refine ⟨fun x => a * u (k*x), ?_, ?_⟩
  · refine ⟨fun x => (a*k) * v (k*x), fun x => (a*k*k) * w (k*x), ?_, ?_⟩
    · exact (continuous_const.mul ((sum_cont σ hedge).comp
          (continuous_const.mul continuous_id))).continuousOn
    · intro x _
      have h₁ := ((du (k*x)).comp x (hlin x)).const_mul a
      have h₂ := ((dv (k*x)).comp x (hlin x)).const_mul (a*k)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · convert h₁.hasDerivWithinAt using 1 <;> ring
      · convert h₂.hasDerivWithinAt using 1 <;> ring
      · rw [abs_mul, abs_of_nonneg ha]
        exact (mul_le_mul_of_nonneg_left (hu _) ha).trans hk1
      · rw [abs_mul, abs_of_nonneg (mul_nonneg ha hkpos.le)]
        exact (mul_le_mul_of_nonneg_left (hv _) (mul_nonneg ha hkpos.le)).trans hk2
      · rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg ha hkpos.le) hkpos.le)]
        exact (mul_le_mul_of_nonneg_left (hw _) (by positivity)).trans hscale.le
  · intro i x hx
    have hi : |k*x - center i| ≤ 1 / 8 := hx
    have h₁ : u (k*x) = sg (σ i) * b (k*x - center i) :=
      sum_single σ hb0 (le_trans hi (by norm_num))
    have h₂ : b (k*x - center i) = 1 := by
      apply profile.one_of_mem_closedBall
      simpa [Metric.mem_closedBall, Real.dist_eq, profile] using hi
    change a * u (k*x) = sg (σ i) * a
    rw [h₁, h₂, mul_one]
    exact mul_comm _ _

/-- A fixed positive uniform margin is attainable for every Boolean labelling
of the midpoints, after division by the square of the grid size. -/
theorem bump_shatter : ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, 1 ≤ K →
    ∃ x : Fin K → ℝ, (∀ i, x i ∈ CW4.seg) ∧ ∀ σ : Fin K → Bool,
      ∃ f : ℝ → ℝ, CW4.UnitC2 f ∧ ∀ i,
        c / (K:ℝ)^2 ≤ (if σ i then 1 else -1 : ℝ) * f (x i) := by
  obtain ⟨c, hc, h⟩ := bump_plateau
  refine ⟨c, hc, ?_⟩
  intro K hK
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  let x : Fin K → ℝ := fun i => center i / (K:ℝ)
  refine ⟨x, ?_, ?_⟩
  · intro i
    constructor
    · dsimp [x, center]; positivity
    · apply (div_le_iff₀ hk).mpr
      have hi : (i.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast i.isLt
      dsimp [center]; linarith
  · intro σ
    obtain ⟨f, hf, he⟩ := h K hK σ
    refine ⟨f, hf, fun i => ?_⟩
    have hx : |(K : ℝ)*x i - ((i.val : ℝ) + 1 / 2)| ≤ 1 / 8 := by
      have hx' : (K : ℝ)*x i = center i := by
        dsimp only [x]; field_simp [hk.ne']
      rw [hx']; change |center i - center i| ≤ 1 / 8
      norm_num
    rw [he i (x i) hx]
    cases hσ : σ i <;> simp

/-- Tilting a normalized witness by a fixed affine target preserves the class
and makes every secant slope at least one eighth on the segment. -/
theorem tilt_witness {g : ℝ → ℝ} (hg : CW4.UnitC2 g) :
    CW4.UnitC2 (fun x => 1 / 4 + x / 4 + g x / 8) ∧
    ∀ x ∈ CW4.seg, ∀ y ∈ CW4.seg, x ≤ y →
      (y-x)/8 ≤ (1/4+y/4+g y/8) - (1/4+x/4+g x/8) := by
  obtain ⟨d, e, he, h⟩ := hg
  constructor
  · refine ⟨fun x => 1/4 + d x/8, fun x => e x/8, he.div_const _, ?_⟩
    intro x hx
    obtain ⟨hd, hde, h₀, h₁, h₂⟩ := h x hx
    have hx' : 0 ≤ x ∧ x ≤ 1 := hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hx₁ := (hasDerivAt_id x).hasDerivWithinAt (s := CW4.seg)
      convert ((hx₁.div_const 4).const_add (1/4:ℝ)).add (hd.div_const 8) using 1
    · convert (hde.div_const 8).const_add (1/4:ℝ) using 1
    · obtain ⟨hl, hr⟩ := abs_le.mp h₀
      apply abs_le.mpr; constructor <;> linarith
    · obtain ⟨hl, hr⟩ := abs_le.mp h₁
      apply abs_le.mpr; constructor <;> linarith
    · obtain ⟨hl, hr⟩ := abs_le.mp h₂
      apply abs_le.mpr; constructor <;> linarith
  · intro x hx y hy hxy
    have hconv : Convex ℝ CW4.seg := convex_Icc _ _
    have hh := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (h z hz).1) (fun z hz => (h z hz).2.2.2.1) hx hy
    simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
    linarith [(abs_le.mp hh).1]

/-- A repeated value in any approximant to a tilted witness identifies
two inputs separated by at most sixteen times the uniform error. -/
theorem short_fiber {g p : ℝ → ℝ} {ε : ℝ} (hg : CW4.UnitC2 g)
    (hp : ∀ t ∈ CW4.seg, |p t - (1/4+t/4+g t/8)| ≤ ε)
    {x y : ℝ} (hx : x ∈ CW4.seg) (hy : y ∈ CW4.seg) (hxy : x ≤ y)
    (heq : p x = p y) : y - x ≤ 16 * ε := by
  have h := (tilt_witness hg).2 x hx y hy hxy
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp (hp x hx)
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp (hp y hy)
  linarith

#print axioms bump_shatter
#print axioms tilt_witness
end CWL
