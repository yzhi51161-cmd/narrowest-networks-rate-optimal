import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

namespace CW3.Analysis
open Set

/-- Sharp one-sided interpolation bound, with derivatives needed only in the open
cell. The endpoints may be boundary points of the original function's domain. -/
theorem chordUpper {f df ddf : ℝ → ℝ} {a b u : ℝ}
    (hab : a ≤ b) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (df t) t)
    (hdd : ∀ t ∈ Ioo a b, HasDerivAt df (ddf t) t)
    (hlo : ∀ t ∈ Ioo a b, -1 ≤ ddf t) :
    f ((1-u)*a + u*b) - ((1-u)*f a + u*f b) ≤ u*(1-u)*(b-a)^2/2 := by
  have hquad (x : ℝ) : HasDerivAt (fun y : ℝ => y*y/2) x x := by
    convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const (2 : ℝ) using 1
    simp
  have hcv : ConvexOn ℝ (Icc a b) (fun t => f t + t*t/2) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => df t + t)
      (f'' := fun t => ddf t + 1) (convex_Icc a b)
    · exact hc.add (by fun_prop)
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hd x hx).add (hquad x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hdd x hx).add (hasDerivAt_id x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      linarith [hlo x hx]
  have h := hcv.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      (sub_nonneg.mpr hu₁) hu₀ (show 1-u+u = 1 by ring)
  simp only [smul_eq_mul] at h
  linarith only [h, show
      (1-u)*(a*a/2) + u*(b*b/2) - ((1-u)*a+u*b)*((1-u)*a+u*b)/2
        = u*(1-u)*(b-a)^2/2 by ring]

/-- Pointwise, sharp cellwise quadratic interpolation remainder. -/
theorem chordAbs {f df ddf : ℝ → ℝ} {a b u : ℝ}
    (hab : a ≤ b) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (df t) t)
    (hdd : ∀ t ∈ Ioo a b, HasDerivAt df (ddf t) t)
    (hbound : ∀ t ∈ Ioo a b, |ddf t| ≤ 1) :
    |f ((1-u)*a + u*b) - ((1-u)*f a + u*f b)| ≤ u*(1-u)*(b-a)^2/2 := by
  apply abs_le.mpr
  constructor
  · have h := chordUpper (f := fun t => -f t) (df := fun t => -df t)
        (ddf := fun t => -ddf t) hab hu₀ hu₁ hc.neg
        (fun t ht => (hd t ht).neg) (fun t ht => (hdd t ht).neg)
        (fun t ht => by have := (abs_le.mp (hbound t ht)).2; linarith)
    dsimp at h
    linarith
  · exact chordUpper hab hu₀ hu₁ hc hd hdd (fun t ht => (abs_le.mp (hbound t ht)).1)

/-- Uniform interpolation error is at most the squared mesh spacing over eight. -/
theorem chordUniform {f df ddf : ℝ → ℝ} {a b u : ℝ}
    (hab : a ≤ b) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (df t) t)
    (hdd : ∀ t ∈ Ioo a b, HasDerivAt df (ddf t) t)
    (hbound : ∀ t ∈ Ioo a b, |ddf t| ≤ 1) :
    |f ((1-u)*a + u*b) - ((1-u)*f a + u*f b)| ≤ (b-a)^2/8 := by
  refine (chordAbs hab hu₀ hu₁ hc hd hdd hbound).trans ?_
  nlinarith [mul_nonneg (sq_nonneg (2*u-1)) (sq_nonneg (b-a))]


/-- Derivatives of the restriction are only taken at interior points. -/
theorem chordUniform_C2 {f : ℝ → ℝ} {a b u : ℝ}
    (hab : a ≤ b) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hc : ContDiffOn ℝ 2 f (Icc a b))
    (hbound : ∀ t ∈ Ioo a b, |deriv (deriv f) t| ≤ 1) :
    |f ((1-u)*a + u*b) - ((1-u)*f a + u*f b)| ≤ (b-a)^2/8 := by
  apply chordUniform hab hu₀ hu₁ hc.continuousOn (df := deriv f)
    (ddf := deriv (deriv f)) _ _ hbound
  · intro t ht
    exact ((hc.contDiffAt (Icc_mem_nhds_iff.mpr ht)).differentiableAt (by norm_num)).hasDerivAt
  · have hc' : ContDiffOn ℝ 1 (deriv f) (Ioo a b) :=
      (hc.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
    intro t ht
    exact ((hc'.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt le_rfl).hasDerivAt


/-- A uniform grid has unnormalized second differences bounded by the square
of its spacing, including the first and last triples. -/
theorem secondDiff_C2 {f : ℝ → ℝ} {x h : ℝ} (hh : 0 ≤ h)
    (hc : ContDiffOn ℝ 2 f (Icc x (x+2*h)))
    (hbound : ∀ t ∈ Ioo x (x+2*h), |deriv (deriv f) t| ≤ 1) :
    |f (x+2*h)-2*f (x+h)+f x| ≤ h^2 := by
  have H := chordUniform_C2 (u := 1/2) (by linarith : x ≤ x+2*h)
    (by norm_num) (by norm_num) hc hbound
  rw [show (1-(1:ℝ)/2)*x + 1/2*(x+2*h) = x+h by ring] at H
  obtain ⟨Hl, Hu⟩ := abs_le.mp H
  apply abs_le.mpr
  constructor <;> linarith

end CW3.Analysis
