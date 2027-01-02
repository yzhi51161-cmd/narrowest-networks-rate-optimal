import CW2.Shift

namespace CW2.Readout

theorem regular_sign (c d : Digit) (ds : List Digit) {u : ℝ} (h : regular (d::ds) u) :
    regular (d::ds) (-sign c*u) := by
  cases hc : c.bit <;> simpa [sign,hc,regular,tent] using h

theorem regular_prefix (pre : List Digit) (d : Digit) (ds : List Digit) {u : ℝ}
    (hu : |u| ≤ 3) (h : regular (d::ds) u) : regular (pre++d::ds) (pack pre u) := by
  induction pre with
  | nil => exact h
  | cons c cs ih =>
    have hp := pack_bounded cs (by norm_num : (8:ℝ)/7 ≤ 3) hu
    have hsmall : |pack cs u/c.base| < 1 := by
      rw [abs_div,abs_of_pos (base_pos c),div_lt_iff₀ (base_pos c)]
      linarith [c.lower]
    constructor
    · change sign c+pack cs u/c.base ≠ 0
      intro hex
      have hb : pack cs u/c.base = -sign c := by linarith
      rw [hb,abs_neg,abs_sign] at hsmall
      exact (lt_irrefl _ hsmall)
    · change regular (cs++d::ds) (tent c (sign c+pack cs u/c.base))
      rw [fold_pack c hp]
      obtain ⟨a,as,ha⟩ := List.exists_cons_of_ne_nil (show cs++d::ds ≠ [] by simp)
      rw [ha] at ih ⊢
      exact regular_sign c a as ih

theorem regular_left (ds : List Digit) {u : ℝ} (hu : u ≤ -2) : regular ds u := by
  induction ds generalizing u with
  | nil => trivial
  | cons d ds ih =>
    constructor
    · linarith
    · apply ih
      rw [tent,abs_of_neg (show u<0 by linarith)]
      nlinarith [d.lower,mul_nonneg (base_pos d).le (show 0 ≤ -2-u by linarith)]

theorem regular_right (e : Digit) (ds : List Digit) {u : ℝ} (hu : 2 ≤ u) :
    regular (e::ds) u := by
  constructor
  · linarith
  · apply regular_left
    rw [tent,abs_of_pos (show 0<u by linarith)]
    nlinarith [e.lower,mul_nonneg (base_pos e).le (show 0 ≤ u-2 by linarith)]

theorem regular_mark (pre : List Digit) (d e : Digit) (ds : List Digit) {z : ℝ}
    (hz : |z| ≤ (3:ℝ)/2) :
    regular (pre++d::e::ds) (pack pre (sign d+z/d.base)+(3/2)/gain pre) := by
  rw [←pack_add]
  have hq : |z/d.base| ≤ (1:ℝ)/4 := by
    rw [abs_div,abs_of_pos (base_pos d),div_le_iff₀ (base_pos d)]
    linarith [d.lower]
  have hsg := abs_le.mp (le_of_eq (abs_sign d))
  obtain ⟨hl,hu⟩ := abs_le.mp hq
  apply regular_prefix pre d (e::ds) (abs_le.mpr ⟨by linarith,by linarith⟩)
  cases hd : d.bit
  · simp only [sign,hd,Bool.false_eq_true,if_false]
    constructor
    · linarith
    · apply regular_right
      rw [tent,abs_of_nonneg (by linarith : 0≤ -1+z/d.base+3/2)]
      nlinarith [d.lower,mul_nonneg (base_pos d).le (show 0≤1/4-z/d.base by linarith)]
  · simp only [sign,hd,if_true]
    constructor
    · linarith
    · apply regular_left
      rw [tent,abs_of_nonneg (by linarith : 0≤ 1+z/d.base+3/2)]
      nlinarith [d.lower,mul_nonneg (base_pos d).le (show 0≤1/4+z/d.base by linarith)]

theorem abs_branch (q : ℝ) : |branch q| = 1 := by
  unfold branch; split <;> norm_num

theorem run_affine (ds : List Digit) (q : ℝ) (hr : regular ds q) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t| ≤ η →
      run ds (q+t) = run ds q + slope ds q*gain ds*t := by
  induction ds generalizing q with
  | nil => exact ⟨1,zero_lt_one,by intro t ht; simp [run,slope,gain]⟩
  | cons d ds ih =>
    obtain ⟨δ,hδ,hchild⟩ := ih (tent d q) hr.2
    let η := min (|q| / 2) (δ/d.base)
    have hb := base_pos d
    have hq := abs_pos.mpr hr.1
    have he : 0 < η := lt_min (by positivity) (div_pos hδ hb)
    refine ⟨η,he,?_⟩
    intro t ht
    have h1 := ht.trans (show η ≤ |q| / 2 from min_le_left _ _)
    have h2 := (le_div_iff₀ hb).mp (ht.trans (show η ≤ δ/d.base from min_le_right _ _))
    have hk := kink_on_branch (a:=q) (t:=1) (v:=t) hr.1 zero_lt_one
      (by simp only [sub_self,abs_zero,zero_add,one_mul]; linarith)
    simp only [kink,one_mul,div_one] at hk
    have ht' : tent d (q+t) = tent d q + branch q*d.base*t := by
      unfold tent
      linear_combination d.base * hk
    have hs : |branch q*d.base*t| ≤ δ := by
      rw [abs_mul,abs_mul,abs_branch,one_mul,abs_of_pos hb,mul_comm]; exact h2
    simp only [run,ht',hchild _ hs,slope,gain]
    ring

theorem gain_append (as bs : List Digit) : gain (as++bs) = gain as*gain bs := by
  induction as with
  | nil => simp [gain]
  | cons d ds ih => simp [gain,ih,mul_assoc]

/-- The orientation seen by the reversible decoder at an actual encoded row. -/
theorem slope_mark (pre : List Digit) (d e : Digit) (ds : List Digit) {z : ℝ}
    (hz : |z| ≤ (3:ℝ)/2) :
    slope (pre++d::e::ds) (pack pre (sign d+z/d.base)+(3/2)/gain pre) = -sign d := by
  let C := pack pre (sign d+z/d.base)
  let q := C+(3/2)/gain pre
  let word := pre++d::e::ds
  have hr : regular word q := regular_mark pre d e ds hz
  obtain ⟨η,hη,ha⟩ := run_affine word q hr
  let t := min ((1:ℝ)/16) (η*gain pre)
  have hp := gain_pos pre
  have ht : 0 < t := lt_min (by norm_num) (mul_pos hη hp)
  have ht1 : |t| ≤ 1/16 := by rw [abs_of_pos ht]; exact min_le_left _ _
  have ht2 : |t/gain pre| ≤ η := by
    rw [abs_div,abs_of_pos hp,abs_of_pos ht,div_le_iff₀ hp]; exact min_le_right _ _
  have hv := ha (t/gain pre) ht2
  have hw := read_digit pre d e ds hz ht1
  change run word (C+(3/2+t)/gain pre) - run word q = _ at hw
  rw [show C+(3/2+t)/gain pre=q+t/gain pre by dsimp [q]; ring,hv] at hw
  have hg := gain_append pre (d::e::ds)
  change gain word = _ at hg
  rw [hg] at hw
  have hfac : slope word q*(gain pre*gain (d::e::ds))*(t/gain pre) =
      slope word q*gain (d::e::ds)*t := by field_simp [hp.ne'] <;> ring
  rw [hfac] at hw
  have hne : gain (d::e::ds)*t ≠ 0 := (mul_pos (gain_pos _) ht).ne'
  change slope word q = -sign d
  apply mul_right_cancel₀ hne
  linear_combination hw

noncomputable def shift (θ lam : ℝ) (ds : List Digit) (z : Plane) : Plane :=
  backward θ ds ((forward θ ds z).1,(forward θ ds z).2+travel θ lam ds 1)
noncomputable def comb (ε : ℝ) (H : ℝ → ℝ) (z : Plane) : Plane := (z.1+ε*H z.2,z.2)
noncomputable def deposition (θ lam ε : ℝ) (ds : List Digit) (H : ℝ → ℝ) (z : Plane) : Plane :=
  shift θ (-lam) ds (comb ε H (shift θ lam ds z))

theorem shift_as_delta {θ : ℝ} (hθ : 0 < θ) (lam : ℝ) (ds : List Digit) (z : Plane) :
    shift θ lam ds z = delta z (disp θ lam ds 1 z) 1 :=
  (disp_as_conjugate hθ zero_lt_one lam ds z).symm

theorem shift_cancel {θ : ℝ} (hθ : 0 < θ) (lam : ℝ) (ds : List Digit) (z : Plane) :
    shift θ (-lam) ds (shift θ lam ds z) = z := by
  unfold shift
  rw [forward_backward hθ]
  dsimp only
  have h : travel θ (-lam) ds 1 = -travel θ lam ds 1 := by unfold travel; ring
  rw [h,add_neg_cancel_right]
  exact backward_forward hθ ds z

theorem deposition_off {θ : ℝ} (hθ : 0 < θ) (lam ε : ℝ) (ds : List Digit)
    (H : ℝ → ℝ) (z : Plane) (h : H (shift θ lam ds z).2 = 0) :
    deposition θ lam ε ds H z = z := by
  have hh : comb ε H (shift θ lam ds z) = shift θ lam ds z := by simp [comb,h]
  rw [deposition,hh,shift_cancel hθ]

/-- An exact deposition on a common decoder cylinder; the intermediate lateral translation
must stay in it. Outside the supporting cylinders use deposition_off, including at folds. -/
theorem deposition_on {θ : ℝ} (hθ : 0 < θ) (lam ε : ℝ) (ds : List Digit)
    (H : ℝ → ℝ) (z v : Plane)
    (ha : disp θ lam ds 1 z = v)
    (hb : disp θ lam ds 1 (z.1+ε*H (z.2+v.2),z.2) = v) :
    deposition θ lam ε ds H z = (z.1+ε*H (z.2+v.2),z.2) := by
  let w : Plane := (z.1+ε*H (z.2+v.2),z.2)
  have heq : comb ε H (shift θ lam ds z) = shift θ lam ds w := by
    rw [shift_as_delta hθ,shift_as_delta hθ,ha,hb]
    dsimp only [comb,delta,w]; ext <;> ring
  rw [deposition,heq,shift_cancel hθ]

end CW2.Readout
