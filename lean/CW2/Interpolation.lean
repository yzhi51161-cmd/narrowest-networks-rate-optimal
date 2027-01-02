import CW2.Wavelet
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FunProp

noncomputable section
open Set
namespace CW2.Dyadic

/-- The quadratic correction gives the sharp chord bound, including both
orientations and endpoints. -/
theorem chord_sharp {f g g' : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x)
    (_hc' : ContinuousOn g (Icc 0 1))
    (hd' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' x) x)
    (hbnd : ∀ x ∈ Ioo (0:ℝ) 1, |g' x|≤1)
    {a b t : ℝ} (ha : a∈Icc 0 1) (hb : b∈Icc 0 1) (ht : 0≤t) (ht' : t≤1) :
    |(1-t)*f a+t*f b-f ((1-t)*a+t*b)|≤(b-a)^2/8 := by
  let F (c z : ℝ) := f z+(c/2)*z^2
  let G (c z : ℝ) := g z+c*z
  have hF (c : ℝ) : ContinuousOn (F c) (Icc 0 1) := by
    unfold F
    exact hc.add (by fun_prop)
  have h' (c z : ℝ) (hz : z∈interior (Icc (0:ℝ) 1)) :
      HasDerivWithinAt (F c) (G c z) (interior (Icc (0:ℝ) 1)) z := by
    have hz' : z∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using hz
    have he := ((hd z hz').add (((hasDerivAt_id z).pow 2).const_mul (c/2))).hasDerivWithinAt
      (s:=interior (Icc (0:ℝ) 1))
    convert he using 1
    simp [G]; ring
  have h'' (c z : ℝ) (hz : z∈interior (Icc (0:ℝ) 1)) :
      HasDerivWithinAt (G c) (g' z+c) (interior (Icc (0:ℝ) 1)) z := by
    have hz' : z∈Ioo (0:ℝ) 1 := by simpa only [interior_Icc] using hz
    have he := ((hd' z hz').add ((hasDerivAt_id z).const_mul c)).hasDerivWithinAt
      (s:=interior (Icc (0:ℝ) 1))
    simpa [G] using he
  have hpos : ConvexOn ℝ (Icc 0 1) (F 1) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (hF 1) (h' 1) (h'' 1) (by
      intro z hz; linarith [(abs_le.mp (hbnd z (by simpa only [interior_Icc] using hz))).1])
  have hneg : ConcaveOn ℝ (Icc 0 1) (F (-1)) :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (hF (-1)) (h' (-1)) (h'' (-1)) (by
      intro z hz; linarith [(abs_le.mp (hbnd z (by simpa only [interior_Icc] using hz))).2])
  have hu := hpos.2 ha hb (sub_nonneg.mpr ht') ht (by ring : 1-t+t=1)
  have hl := hneg.2 ha hb (sub_nonneg.mpr ht') ht (by ring : 1-t+t=1)
  simp only [smul_eq_mul,F] at hu hl
  have hprod : t*(1-t)≤1/4 := by nlinarith [sq_nonneg (2*t-1)]
  have hbound := mul_le_mul_of_nonneg_right hprod (sq_nonneg (b-a))
  exact abs_le.mpr ⟨by nlinarith only [hu,hbound],by nlinarith only [hl,hbound]⟩

/-- We retain the old weaker interface for the direct interpolation fallback. -/
theorem chord_error {f g g' : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x)
    (hc' : ContinuousOn g (Icc 0 1))
    (hd' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' x) x)
    (hbnd : ∀ x ∈ Ioo (0:ℝ) 1, |g' x|≤1)
    {a b t : ℝ} (ha : a∈Icc 0 1) (hb : b∈Icc 0 1) (ht : 0≤t) (ht' : t≤1) :
    |(1-t)*f a+t*f b-f ((1-t)*a+t*b)|≤(b-a)^2/4 :=
  (chord_sharp hc hd hc' hd' hbnd ha hb ht ht').trans (by nlinarith [sq_nonneg (b-a)])

def grid (a s : ℝ) (i : ℕ) := a+s*(i:ℝ)

theorem grid_mid {f g g' : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x)
    (hc' : ContinuousOn g (Icc 0 1))
    (hd' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' x) x)
    (hbnd : ∀ x ∈ Ioo (0:ℝ) 1, |g' x| ≤ 1)
    (a s : ℝ) (m : ℕ) (hdom : ∀ i ≤ m, grid a s i ∈ Icc 0 1) :
    MidBound m (fun i => f (grid a s i)) (s^2/2) := by
  intro i hi
  have h := chord_sharp hc hd hc' hd' hbnd (hdom i (by omega)) (hdom (i+2) hi)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show (1/2:ℝ) ≤ 1 by norm_num)
  have hx : (1-(1/2:ℝ))*grid a s i+(1/2)*grid a s (i+2) = grid a s (i+1) := by
    simp [grid]; ring
  have hh : (grid a s (i+2)-grid a s i)^2/8 = s^2/2 := by simp [grid]; ring
  rw [hx,hh] at h
  unfold mid
  rw [abs_sub_comm]
  have e (u v:ℝ) : (u+v)/2=(1-(1/2:ℝ))*u+(1/2)*v := by ring
  rw [e]
  exact h

/-- Every resampling is an exact dyadic subset of the physical row. -/
theorem trueMid_grid {f g g' : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x)
    (hc' : ContinuousOn g (Icc 0 1))
    (hd' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' x) x)
    (hbnd : ∀ x ∈ Ioo (0:ℝ) 1, |g' x|≤1)
    (a s : ℝ) (R r : ℕ)
    (hdom : ∀ i≤4*2^R, grid a ((2:ℝ)^r*s) i∈Icc 0 1) :
    TrueMid (s^2) R r (fun i => f (grid a ((2:ℝ)^r*s) i)) := by
  induction R generalizing r with
  | zero =>
    have h := grid_mid hc hd hc' hd' hbnd a ((2:ℝ)^r*s) 4 (by simpa using hdom)
    have e : ((2:ℝ)^r*s)^2=(4:ℝ)^r*s^2 := by
      rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    simpa only [TrueMid,e] using h
  | succ R ih =>
    constructor
    · have h := grid_mid hc hd hc' hd' hbnd a ((2:ℝ)^r*s) _ hdom
      have e : ((2:ℝ)^r*s)^2=(4:ℝ)^r*s^2 := by
        rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]; norm_num
      simpa only [e] using h
    · have e (i : ℕ) : grid a ((2:ℝ)^(r+1)*s) i=grid a ((2:ℝ)^r*s) (2*i) := by
        simp [grid,pow_succ]; ring
      have hnext : ∀ i≤4*2^R, grid a ((2:ℝ)^(r+1)*s) i∈Icc 0 1 := by
        intro i hi
        rw [e]; apply hdom; rw [pow_succ]; omega
      simpa only [e] using ih (r+1) hnext

theorem row_error {f g g' : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x)
    (hc' : ContinuousOn g (Icc 0 1))
    (hd' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (g' x) x)
    (hbnd : ∀ x ∈ Ioo (0:ℝ) 1, |g' x| ≤ 1)
    (a s : ℝ) (R : ℕ) (hdom : ∀ i ≤ 4*2^R, grid a s i ∈ Icc 0 1)
    {i : ℕ} (hi : i < 4*2^R) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |quantSpline (s^2) R 0 (fun i => f (grid a s i)) i t
        - f (a+s*((i:ℝ)+t))| ≤ (5197/18432:ℝ)*s^2 := by
  have hg := trueMid_grid hc hd hc' hd' hbnd a s R 0 (by simpa using hdom)
  simp only [pow_zero,one_mul] at hg
  have hl : Lifted (4*2^R) (s^2) 0 (fun i => f (grid a s i)) (fun i => f (grid a s i)) := by
    constructor
    · intros; rfl
    · simp [perturb]
  have hq := quantSpline_error (sq_nonneg s) R 0 _ _ hg hl i hi t ht ht'
  have hq := hq.trans (shapeBudget_bound (sq_nonneg s) (R+1) i ht ht')
  have hc0 := chord_sharp hc hd hc' hd' hbnd (hdom i hi.le) (hdom (i+1) hi) ht ht'
  have hx : (1-t)*grid a s i+t*grid a s (i+1) = a+s*((i:ℝ)+t) := by
    simp [grid]; ring
  have he : (grid a s (i+1)-grid a s i)^2/8=s^2/8 := by simp [grid]; ring
  rw [hx,he] at hc0
  change |seg (fun i => f (grid a s i)) i t-f (a+s*((i:ℝ)+t))| ≤ _ at hc0
  have e := abs_sub_le (quantSpline (s^2) R 0 (fun i => f (grid a s i)) i t)
    (seg (fun i => f (grid a s i)) i t) (f (a+s*((i:ℝ)+t)))
  linarith

end CW2.Dyadic
