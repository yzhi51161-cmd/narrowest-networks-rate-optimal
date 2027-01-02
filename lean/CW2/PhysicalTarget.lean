import CW2.GlobalTarget
import CW2.PhysicalCoarse

noncomputable section
namespace CW2.Physical
open Dyadic

/-- A single finite hinge expression depending on f and grid dimensions only. -/
def target (f : ℝ→ℝ) (D : ℝ) (R last : ℕ) : HingeSum :=
  targetSpline ((1/D)^2) R last (sample f (4*2^R) D) D

theorem target_error {f : ℝ→ℝ} (hf : InBall f) (R last : ℕ) (D : ℝ)
    (hD : 0<D) (hspan : D=startX (4*2^R) last+4*2^R) (x : ℝ) (hx : x∈interval) :
    |(target f D R last).run x-f x| ≤ (5197/18432:ℝ)*(1/D)^2 := by
  let P : ℝ := 4*2^R
  have hp : 0<P := by dsimp [P]; positivity
  have hxe : D*x≤startX P last+P := by
    change D= startX P last+P at hspan
    rw [←hspan]; simpa using mul_le_mul_of_nonneg_left hx.2 hD.le
  have hloc := locate_row hp last (mul_nonneg hD.le hx.1) hxe
  have mono : ∀ i≤last, left P i+P≤D := by
    intro i hi; rw [hspan]
    change (i:ℝ)*(P+1)+P≤(last:ℝ)*(P+1)+P
    gcongr
  rcases hloc with ⟨i,hi,hx0,hx1⟩|⟨i,hi,hx0,hx1⟩
  · let p := rowPhase P i (D*x)
    obtain ⟨p0,p1⟩ := rowPhase_range i hx0 hx1
    have h := core_error hf R i D hD (mono i hi) p p0 p1
    have q : physical P D i p=x := by
      unfold physical p
      rw [rowPhase_eq,phase_invol]
      change (startX P i+(D*x-startX P i))/D=x
      field_simp; ring
    change |rowSpline ((1/D)^2) R 0 (sample f P D i) p-f (physical P D i p)|≤_ at h
    rw [q] at h
    simpa only [target,targetSpline_core _ _ _ _ _ _ _ hi hx0 hx1] using h
  · let t := D*x-(startX P i+P)
    have ht : 0≤t := by dsimp [t]; linarith
    have ht' : t≤1 := by dsimp [t]; rw [startX_succ] at hx1; linarith
    have hend : left P (i+1) ≤ D := by linarith [mono (i+1) hi]
    have h := gap_error hf D R i hD hend t ht ht'
    change |(1-t)*knot f D R i 2+t*knot f D R (i+1) 0-f ((left P i+P+t)/D)|≤_ at h
    have q : (left P i+P+t)/D=x := by dsimp [t,left,startX]; field_simp; ring
    rw [q] at h
    rw [target,targetSpline_gap _ _ _ i _ D x hx0 hx1]
    have he : D*x=(i:ℝ)*(2*(2:ℝ)^(R+1)+1)+2*2^(R+1)+t := by
      dsimp [t,startX,P]; rw [pow_succ]; ring
    rw [he,globalCoarse2_gap (show 0<(2:ℝ)^(R+1) by positivity) _ last i hi t ht ht']
    exact h

end CW2.Physical
