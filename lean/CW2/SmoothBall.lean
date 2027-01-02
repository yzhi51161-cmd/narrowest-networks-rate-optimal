import CW2.Interpolation
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
open Set
namespace CW2.Dyadic

def interval := Icc (0:ℝ) 1
def d1 (f : ℝ → ℝ) := derivWithin f interval
def d2 (f : ℝ → ℝ) := derivWithin (d1 f) interval

/-- The closed-interval C² unit ball. All derivatives, including endpoints, are relative
to [0,1]. No extension with prescribed norms is assumed. -/
def InBall (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f interval ∧ ∀ x ∈ interval, |f x| ≤ 1 ∧ |d1 f x| ≤ 1 ∧ |d2 f x| ≤ 1

theorem inBall_calculus {f : ℝ → ℝ} (hf : InBall f) :
    ContinuousOn f interval ∧ (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (d1 f x) x) ∧
    ContinuousOn (d1 f) interval ∧
    (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (d1 f) (d2 f x) x) ∧
    (∀ x ∈ Ioo (0:ℝ) 1, |d2 f x| ≤ 1) := by
  obtain ⟨h, hb⟩ := hf
  have hu : UniqueDiffOn ℝ interval := uniqueDiffOn_Icc_zero_one
  have hx : ContDiffOn ℝ 1 (d1 f) interval := h.derivWithin hu (by norm_num)
  refine ⟨h.continuousOn, ?_, hx.continuousOn, ?_, ?_⟩
  · intro x hxi
    exact ((h.differentiableOn (by norm_num) x ⟨hxi.1.le,hxi.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hxi.1 hxi.2)
  · intro x hxi
    exact ((hx.differentiableOn_one x ⟨hxi.1.le,hxi.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hxi.1 hxi.2)
  · intro x hxi
    exact (hb x ⟨hxi.1.le,hxi.2.le⟩).2.2

theorem ball_row_error {f : ℝ → ℝ} (hf : InBall f) (a s : ℝ) (R : ℕ)
    (hdom : ∀ i ≤ 4*2^R, grid a s i ∈ interval)
    {i : ℕ} (hi : i < 4*2^R) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |quantSpline (s^2) R 0 (fun i => f (grid a s i)) i t
        - f (a+s*((i:ℝ)+t))| ≤ (5197/18432:ℝ)*s^2 := by
  obtain ⟨hc,hd,hc',hd',hb⟩ := inBall_calculus hf
  exact row_error hc hd hc' hd' hb a s R hdom hi ht ht'

end CW2.Dyadic
