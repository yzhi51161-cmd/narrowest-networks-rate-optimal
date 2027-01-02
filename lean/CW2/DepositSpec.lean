import CW2.Bank

namespace CW2.Readout

/-- A fold cannot cause leakage from a comb which vanishes throughout the displacement band. -/
theorem deposition_off_band {θ : ℝ} (hθ : 0<θ) (lam ε : ℝ) (ds : List Digit)
    (H : ℝ→ℝ) (z : Plane)
    (hoff : ∀ a, |a-z.2|≤(1+θ)^ds.length*|lam| → H a=0) :
    deposition θ lam ε ds H z = z := by
  apply deposition_off hθ
  apply hoff
  rw [shift_as_delta hθ]
  simpa [delta] using (disp_bound hθ zero_lt_one lam ds z).2

/-- Reserve half the common row radius for the writing shear. The normalized displacement
is independent of its scale on this rectangle. -/
theorem deposition_core {θ : ℝ} (hθ : 0<θ) (lam ε : ℝ) (ds : List Digit)
    (H : ℝ→ℝ) (z v : Plane) (q r M : ℝ)
    (hc : ∀ a : Plane, |a.1-q|≤r → |a.2|≤M → disp θ lam ds 1 a=v)
    (hz : |z.1-q|≤r/2) (hp : |z.2|≤M) (hε : |ε*H (z.2+v.2)|≤r/2) :
    deposition θ lam ε ds H z = (z.1+ε*H (z.2+v.2),z.2) := by
  apply deposition_on hθ lam ε ds H z v
  · apply hc z _ hp
    linarith [abs_nonneg (z.1-q)]
  · apply hc (z.1+ε*H (z.2+v.2),z.2) _ hp
    change |z.1+ε*H (z.2+v.2)-q|≤r
    rw [show z.1+ε*H (z.2+v.2)-q=(z.1-q)+ε*H (z.2+v.2) by ring]
    exact (abs_add_le _ _).trans (by linarith)

/-- Uniform error of an active tooth after dividing by the writing scale. -/
theorem tooth_error (H : ℝ→ℝ) (L : ℝ) (h : ∀ a b, |H a-H b|≤L*|a-b|)
    (p v t p0 B : ℝ) :
    |B*H (p+v)-B*H (p0+t)|≤|B| * (L*(|p-p0|+|v-t|)) := by
  rw [←mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hL : 0≤L := by
    have hh := h 1 0
    norm_num at hh
    linarith [abs_nonneg (H 1-H 0)]
  refine (h _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
  rw [show p+v-(p0+t)=(p-p0)+(v-t) by ring]
  exact abs_add_le _ _

end CW2.Readout
