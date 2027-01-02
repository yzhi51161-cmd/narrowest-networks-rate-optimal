import CW2.GlobalTarget
import CW2.RowDetails

noncomputable section
namespace CW2.Physical
open Dyadic

/-- The kth coarse knot in *increasing physical* order, not travel order. -/
def knot (f : ℝ→ℝ) (D : ℝ) (R i k : ℕ) : ℝ :=
  let P := 4*(2:ℝ)^R
  baseRow R (sample f P D i) (phase P i ((k:ℝ)*2^(R+1)))

theorem coarse_chord (f : ℝ→ℝ) (D : ℝ) (R i k : ℕ) (hk : k<2)
    (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    baseRow R (sample f (4*2^R) D i)
      (phase (4*2^R) i (((k:ℝ)+t)*2^(R+1))) =
      (1-t)*knot f D R i k+t*knot f D R i (k+1) := by
  exact coarse_row_piece R i k (sample f (4*2^R) D) hk t ht ht'

@[simp] theorem knot_left (f : ℝ→ℝ) (D : ℝ) (R i : ℕ) :
    knot f D R i 0=f (left (4*2^R) i /D) := by
  unfold knot
  by_cases hi : Table.forward i=true
  · simp [phase,hi,baseRow_left,sample,physical]
  · simp [phase,hi,baseRow_right,sample,physical]

@[simp] theorem knot_right (f : ℝ→ℝ) (D : ℝ) (R i : ℕ) :
    knot f D R i 2=f ((left (4*2^R) i +4*2^R)/D) := by
  unfold knot
  have hp : (2:ℝ)*2^(R+1)=4*2^R := by rw [pow_succ]; ring
  simp only [Nat.cast_ofNat]
  rw [hp]
  by_cases hi : Table.forward i=true
  · simp [phase,hi,baseRow_right,sample,physical]
  · simp [phase,hi,baseRow_left,sample,physical]

theorem gap_error {f : ℝ→ℝ} (hf : InBall f) (D : ℝ) (R i : ℕ) (hD : 0<D)
    (h₁ : left (4*2^R) (i+1) ≤ D) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    |(1-t)*knot f D R i 2+t*knot f D R (i+1) 0-
        f ((left (4*2^R) i+4*2^R+t)/D)| ≤ (5197/18432:ℝ)*(1/D)^2 := by
  let P := 4*(2:ℝ)^R
  have hP : 0≤P := by dsimp [P]; positivity
  have hL : 0≤left P i := by unfold left; positivity
  have hstep : left P (i+1)=left P i+P+1 := by simp [left]; ring
  have h₁' : left P i+P+1≤D := by simpa [←hstep] using h₁
  have hA : (left P i+P)/D∈interval := ⟨div_nonneg (by linarith) hD.le,(div_le_one hD).mpr (by linarith)⟩
  have hB : (left P i+P+1)/D∈interval := ⟨div_nonneg (by linarith) hD.le,(div_le_one hD).mpr h₁'⟩
  obtain ⟨hc,hd,hc',hd',hb⟩ := inBall_calculus hf
  have hh := chord_error hc hd hc' hd' hb hA hB ht ht'
  have e : (1-t)*((left P i+P)/D)+t*((left P i+P+1)/D)=(left P i+P+t)/D := by ring
  have ε : (left P i+P+1)/D-(left P i+P)/D=1/D := by ring
  rw [e,ε] at hh
  simp only [knot_left,knot_right]
  change |(1-t)*f ((left P i+P)/D)+t*f (left P (i+1)/D)-f ((left P i+P+t)/D)| ≤ _
  rw [hstep]
  exact hh.trans (by nlinarith [sq_nonneg (1/D)])
end CW2.Physical
