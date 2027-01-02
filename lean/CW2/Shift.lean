import CW2.Readout

namespace CW2.Readout

abbrev Plane := ℝ × ℝ
noncomputable def step (θ : ℝ) (d : Digit) (z : Plane) : Plane := (tent d z.1 - θ*z.2, z.1)
noncomputable def back (θ : ℝ) (d : Digit) (z : Plane) : Plane := (z.2,(tent d z.2-z.1)/θ)
noncomputable def forward (θ : ℝ) : List Digit → Plane → Plane
  | [], z => z
  | d::ds,z => forward θ ds (step θ d z)
noncomputable def backward (θ : ℝ) : List Digit → Plane → Plane
  | [], z => z
  | d::ds,z => back θ d (backward θ ds z)
theorem backward_forward {θ : ℝ} (h : 0 < θ) (ds : List Digit) (z : Plane) :
    backward θ ds (forward θ ds z) = z := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih =>
    simp only [backward,forward,ih,back,step]
    apply Prod.ext
    · rfl
    · dsimp; field_simp [ne_of_gt h]; ring

theorem forward_backward {θ : ℝ} (h : 0 < θ) (ds : List Digit) (z : Plane) :
    forward θ ds (backward θ ds z) = z := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih =>
    have hstep (v : Plane) : step θ d (back θ d v) = v := by
      apply Prod.ext
      · dsimp [step,back]; field_simp [ne_of_gt h]; ring
      · rfl
    simp only [backward,forward,hstep,ih]

noncomputable def delta (z a : Plane) (u : ℝ) : Plane := (z.1+u*a.1,z.2+u*a.2)
noncomputable def kink (q t y : ℝ) : ℝ := (|q| - |q+t*y|)/t
theorem kink_abs {t : ℝ} (ht : 0 < t) (q y : ℝ) : |kink q t y| ≤ |y| := by
  rw [kink,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  calc
    |(|q| - |q+t*y|)| ≤ |q-(q+t*y)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |y| * t := by rw [show q-(q+t*y)=-(t*y) by ring,abs_neg,abs_mul,abs_of_pos ht,mul_comm]

noncomputable def disp (θ lam : ℝ) : List Digit → ℝ → Plane → Plane
  | [],_,_ => (0,lam)
  | d::ds,u,z =>
    let t := u*θ/d.base
    let b := disp θ lam ds t (step θ d z)
    (θ*b.2/d.base, kink z.1 t b.2 - b.1/d.base)

noncomputable def travel (θ lam : ℝ) (ds : List Digit) (u : ℝ) : ℝ := u*lam*θ^ds.length/gain ds

theorem step_delta {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u) (d : Digit) (z b : Plane) :
    step θ d (delta z (θ*b.2/d.base,kink z.1 (u*θ/d.base) b.2-b.1/d.base) u)
      = delta (step θ d z) b (u*θ/d.base) := by
  have hb := (base_pos d).ne'
  apply Prod.ext
  · dsimp [delta,step,kink,tent]
    rw [show z.1+u*(θ*b.2/d.base)=z.1+(u*θ/d.base)*b.2 by ring]
    field_simp [hb,hθ.ne',hu.ne'] <;> ring
  · dsimp [delta,step]; ring

/-- Conjugation by the finite reversible tent word, including at all folds. -/
theorem disp_spec {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u) (lam : ℝ) (ds : List Digit) (z : Plane) :
    forward θ ds (delta z (disp θ lam ds u z) u) =
    ((forward θ ds z).1,(forward θ ds z).2 + travel θ lam ds u) := by
  induction ds generalizing u z with
  | nil => simp [forward,disp,delta,travel,gain]
  | cons d ds ih =>
    simp only [forward,disp,step_delta hθ hu,ih (div_pos (mul_pos hu hθ) (base_pos d))]
    simp only [travel,gain,List.length_cons,pow_succ]
    congr 1
    ring

theorem disp_as_conjugate {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u) (lam : ℝ) (ds : List Digit) (z : Plane) :
    delta z (disp θ lam ds u z) u =
    backward θ ds ((forward θ ds z).1,(forward θ ds z).2+travel θ lam ds u) := by
  rw [←disp_spec hθ hu lam ds z,backward_forward hθ]

/-- Uniform fold estimate on both coordinates; the second-coordinate bound tends to |lam|. -/
theorem disp_bound {θ u : ℝ} (hθ : 0 < θ) (hu : 0 < u) (lam : ℝ) (ds : List Digit) (z : Plane) :
    let A := (1+θ)^ds.length*|lam|
    |(disp θ lam ds u z).1| ≤ θ*A ∧ |(disp θ lam ds u z).2| ≤ A := by
  dsimp only
  induction ds generalizing u z with
  | nil => simp [disp,le_of_lt hθ,mul_nonneg]
  | cons d ds ih =>
    let t := u*θ/d.base
    let b := disp θ lam ds t (step θ d z)
    let A := (1+θ)^ds.length*|lam|
    have ht : 0 < t := div_pos (mul_pos hu hθ) (base_pos d)
    obtain ⟨hb1,hb2⟩ := ih ht (step θ d z)
    change |b.1| ≤ θ*A at hb1
    change |b.2| ≤ A at hb2
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 1 ≤ d.base := by linarith [d.lower]
    have hBA (x : ℝ) (hx : 0 ≤ x) : x / d.base ≤ x :=
      (div_le_iff₀ (base_pos d)).2 (by nlinarith [mul_nonneg hx (sub_nonneg.mpr hB)])
    change |θ*b.2/d.base| ≤ θ*((1+θ)^(d::ds).length*|lam|) ∧
      |kink z.1 t b.2-b.1/d.base| ≤ (1+θ)^(d::ds).length*|lam|
    rw [show (1+θ)^(d::ds).length*|lam|=(1+θ)*A by simp only [List.length_cons,pow_succ,A]; ring]
    constructor
    · rw [abs_div,abs_of_pos (base_pos d),abs_mul,abs_of_pos hθ]
      exact (hBA _ (mul_nonneg hθ.le (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hθ.le hA]) hθ.le)
    · calc
        |kink z.1 t b.2 - b.1/d.base| ≤ |kink z.1 t b.2| + |b.1/d.base| := abs_sub _ _
        _ ≤ |b.2|+|b.1| := add_le_add (kink_abs ht _ _) (by rw [abs_div,abs_of_pos (base_pos d)]; exact hBA _ (abs_nonneg _))
        _ ≤ _ := by nlinarith

noncomputable def branch (q : ℝ) : ℝ := if q < 0 then 1 else -1
noncomputable def slope : List Digit → ℝ → ℝ
  | [],_ => 1
  | d::ds,q => branch q * slope ds (tent d q)
def regular : List Digit → ℝ → Prop
  | [],_ => True
  | d::ds,q => q ≠ 0 ∧ regular ds (tent d q)

noncomputable def linearDisp (lam : ℝ) : List Digit → ℝ → ℝ → Plane
  | [],_,_ => (0,lam)
  | d::ds,q,θ =>
    let v := linearDisp lam ds (tent d q) θ
    (θ*v.2/d.base,branch q*v.2-v.1/d.base)

theorem linearDisp_zero (lam : ℝ) (ds : List Digit) (q : ℝ) :
    linearDisp lam ds q 0 = (0,slope ds q*lam) := by
  induction ds generalizing q with
  | nil => simp [linearDisp,slope]
  | cons d ds ih => simp [linearDisp,slope,ih,mul_assoc]

theorem linearDisp_continuous (lam : ℝ) (ds : List Digit) (q : ℝ) : Continuous (linearDisp lam ds q) := by
  induction ds generalizing q with
  | nil => exact continuous_const
  | cons d ds ih =>
    have h := ih (tent d q)
    change Continuous (fun θ : ℝ =>
      (θ*(linearDisp lam ds (tent d q) θ).2/d.base,
        branch q*(linearDisp lam ds (tent d q) θ).2-(linearDisp lam ds (tent d q) θ).1/d.base))
    fun_prop

theorem tent_lip (d : Digit) (a b : ℝ) : |tent d a - tent d b| ≤ d.base*|a-b| := by
  rw [show tent d a-tent d b = d.base*(|b|-|a|) by unfold tent; ring,abs_mul,abs_of_pos (base_pos d),abs_sub_comm |b| |a|]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (base_pos d).le

theorem kink_on_branch {q a t v : ℝ} (hq : q ≠ 0) (ht : 0 < t)
    (ha : |a-q|+|t*v| < |q|) : kink a t v = branch q*v := by
  have h1 := abs_le.mp (le_refl |a-q|)
  have h2 := abs_le.mp (le_refl |t*v|)
  rcases lt_or_gt_of_ne hq with hn | hp
  · rw [abs_of_neg hn] at ha
    rw [kink,branch,if_pos hn, abs_of_nonpos (by linarith : a ≤ 0),
        abs_of_nonpos (by linarith : a+t*v ≤ 0)]
    field_simp [ht.ne']; ring
  · rw [abs_of_pos hp] at ha
    rw [kink,branch,if_neg (not_lt_of_ge hp.le),abs_of_nonneg (by linarith : 0 ≤ a),
        abs_of_nonneg (by linarith : 0 ≤ a+t*v)]
    field_simp [ht.ne']; ring

/-- One open row cylinder works for every bounded second coordinate and every normalization 0<u≤1. -/
theorem local_disp (lam : ℝ) (ds : List Digit) (q M : ℝ) (hM : 0 ≤ M) (hr : regular ds q) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {θ u : ℝ} (z : Plane),
      0 < θ → θ ≤ η → 0 < u → u ≤ 1 → |z.1-q| ≤ η → |z.2| ≤ M →
        disp θ lam ds u z = linearDisp lam ds q θ := by
  induction ds generalizing q M with
  | nil => exact ⟨1,zero_lt_one,le_rfl,by intros; rfl⟩
  | cons d ds ih =>
    obtain ⟨δ,hδ,hδ1,hchild⟩ := ih (tent d q) (|q|+1) (by positivity) hr.2
    let A : ℝ := (2:ℝ)^ds.length*|lam|
    have hA : 0 ≤ A := by dsimp [A]; positivity
    let η := min (min δ 1) (min (δ/(d.base+M+1)) (|q| / (2*(1+A))))
    have he : 0 < η := by
      dsimp [η]; have hq := abs_pos.mpr hr.1; have hb := base_pos d; positivity
    have hδe : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have he1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have he2 : η ≤ δ/(d.base+M+1) := (min_le_right _ _).trans (min_le_left _ _)
    have he3 : η ≤ |q| / (2*(1+A)) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨η,he,he1,?_⟩
    intro θ u z hθ hθe hu hu1 hz1 hz2
    let t := u*θ/d.base
    have hb := base_pos d
    have ht : 0 < t := div_pos (mul_pos hu hθ) hb
    have htθ : t ≤ θ := (div_le_iff₀ hb).2 (by nlinarith [mul_nonneg hθ.le (show 0 ≤ d.base-u by linarith [d.lower])])
    have hθ1 := hθe.trans he1
    have hnext1 : |(step θ d z).1-tent d q| ≤ δ := by
      change |tent d z.1 - θ*z.2 - tent d q| ≤ δ
      rw [show tent d z.1-θ*z.2-tent d q = (tent d z.1-tent d q)-(θ*z.2) by ring]
      have hsum := abs_sub (tent d z.1-tent d q) (θ*z.2)
      rw [abs_mul,abs_of_pos hθ] at hsum
      have hge := (le_div_iff₀ (show 0 < d.base+M+1 by linarith)).mp he2
      have ha := (tent_lip d z.1 q).trans (mul_le_mul_of_nonneg_left hz1 hb.le)
      have hc := mul_le_mul hθe hz2 (abs_nonneg _) he.le
      linarith only [hsum,hge,ha,hc,he]
    have hnext2 : |(step θ d z).2| ≤ |q|+1 := by
      change |z.1| ≤ _
      calc
        |z.1| = |(z.1-q)+q| := by congr 1; ring
        _ ≤ |z.1-q|+|q| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hc := hchild (step θ d z) hθ (hθe.trans hδe) ht (htθ.trans hθ1) hnext1 hnext2
    let v := disp θ lam ds t (step θ d z)
    have hv : |v.2| ≤ A := by
      refine (disp_bound hθ ht lam ds (step θ d z)).2.trans ?_
      dsimp [A]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith : 1+θ ≤ 2) _) (abs_nonneg _)
    have hk : |z.1-q|+|t*v.2| < |q| := by
      rw [abs_mul,abs_of_pos ht]
      have hh := (le_div_iff₀ (show 0<2*(1+A) by positivity)).mp he3
      have htv := mul_le_mul (htθ.trans hθe) hv (abs_nonneg _) he.le
      linarith only [hz1,htv,hh,abs_pos.mpr hr.1]
    change (θ*v.2/d.base,kink z.1 t v.2-v.1/d.base) = _
    rw [kink_on_branch hr.1 ht hk]
    change (θ*(disp θ lam ds t (step θ d z)).2/d.base,
      branch q*(disp θ lam ds t (step θ d z)).2-(disp θ lam ds t (step θ d z)).1/d.base)=_
    rw [hc]; rfl

end CW2.Readout
