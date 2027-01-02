import CW3.Green

noncomputable section
namespace CW3.Approx
open Set

def coarse (f : ℝ → ℝ) (n m j : ℕ) := b f (n*m) (j*m)
def row (f : ℝ → ℝ) (n m j : ℕ) (u : ℝ) :=
  hingeReadout (fun r => b f (n*m) (j*m+r)) (m-1) ((m:ℝ)*u)
def control (f : ℝ → ℝ) (n m j r : ℕ) : ℤ := curvature f (n*m) (j*m+r)

theorem grid_row (n m j : ℕ) {u : ℝ} (hn : 0 < n) (hm : 0 < m) :
    (((j*m:ℕ):ℝ)+(m:ℝ)*u)*h (n*m) = ((j:ℝ)+u)/n := by
  unfold h; push_cast; field_simp

theorem row_approx {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m j : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hj : j < n) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |row f n m j u-lift f (((j:ℝ)+u)/n)| ≤ 3*eta (n*m)/8 := by
  have hs : j*m+m ≤ n*m := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right m (show j+1 ≤ n by omega)
  have hw := row_error hf (Nat.mul_pos hn hm) hm hs hu
  rw [grid_row n m j hn hm] at hw; exact hw

theorem row_formula (f : ℝ → ℝ) {n m j : ℕ} (hm : 0 < m) (u : ℝ) :
    row f n m j u = lin u (coarse f n m j) (coarse f n m (j+1)) -
      ((m:ℝ)*step (n*m)) * ∑ r ∈ Finset.range (m-1),
        (control f n m j r:ℝ)*green m (r+1) u := by
  simpa only [row,coarse,control,Nat.succ_mul] using row_green f (n*m) (j*m) hm u

theorem control_bounds {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m j r : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hj : j < n) (hr : r < m-1) :
    -3 ≤ control f n m j r ∧ control f n m j r ≤ 3 := by
  apply second_bound hf (Nat.mul_pos hn hm)
  calc
    j*m+r+2 ≤ j*m+m := by omega
    _ = (j+1)*m := (Nat.succ_mul j m).symm
    _ ≤ n*m := Nat.mul_le_mul_right m hj

theorem coarse_approx {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m j : ℕ}
    (hn : 0<n) (hm : 0 < m) :
    |coarse f n m j - lift f ((j:ℝ)/n)| ≤ eta (n*m)/4 := by
  have ha := node_error (Nat.mul_pos hn hm) f (j*m)
  have he : atGrid (n*m) (j*m)=(j:ℝ)/n := by dsimp [atGrid,h]; push_cast; field_simp
  rwa [he] at ha

theorem coarse_bound {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m j : ℕ}
    (hn : 0<n) (hm : 0 < m) (hj : j ≤ n) :
    -1-eta (n*m)/4 ≤ coarse f n m j ∧ coarse f n m j ≤ 3+eta (n*m)/4 := by
  have hh : (j:ℝ)/n ∈ CW4.seg := ⟨by positivity, (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hj)⟩
  have ha := abs_le.mp (coarse_approx hf (j:=j) hn hm)
  obtain ⟨d,e,he,H⟩ := hf
  obtain ⟨hl,hu⟩ := abs_le.mp (H _ hh).2.2.1
  unfold lift at ha
  constructor <;> linarith [hh.1,hh.2]

theorem coarse_gap {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m i j : ℕ}
    (hn : 0<n) (hm : 0 < m) (hij : i ≤ j) (hj : j ≤ n) :
    (1-h (n*m)/2)*(((j:ℝ)-i)/n) ≤ coarse f n m j-coarse f n m i := by
  have hh := b_span hf (Nat.mul_pos hn hm) (Nat.mul_le_mul_right m hij) (Nat.mul_le_mul_right m hj)
  have ha : (((j*m:ℕ):ℝ)-(i*m:ℕ))*h (n*m) = ((j:ℝ)-i)/n := by
    unfold h; push_cast; field_simp
  rwa [ha] at hh

theorem row_gap_left {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m i j : ℕ}
    (hn : 0<n) (hm : 0 < m) (hij : i ≤ j) (hj : j < n)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (1-h (n*m)/2)*(((j:ℝ)+u-i)/n) ≤ row f n m j u - coarse f n m i := by
  have hs : j*m+m≤n*m := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right m (show j+1≤n by omega)
  have hh := row_lower_from hf (Nat.mul_pos hn hm) hm hs (Nat.mul_le_mul_right m hij) hu
  have ha : (((j*m:ℕ):ℝ)+(m:ℝ)*u-(i*m:ℕ))*h (n*m) = ((j:ℝ)+u-i)/n := by
    unfold h; push_cast; field_simp

  rwa [ha] at hh

theorem row_gap_right {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m i j : ℕ}
    (hn : 0<n) (hm : 0 < m) (hji : j < i) (hi : i ≤ n)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (1-h (n*m)/2)*(((i:ℝ)-j-u)/n) ≤ coarse f n m i - row f n m j u := by
  have hs : j*m+m ≤ i*m := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right m (show j+1 ≤ i by omega)
  have hh := row_upper_to hf (Nat.mul_pos hn hm) hm hs (Nat.mul_le_mul_right m hi) hu
  have ha : (((i*m:ℕ):ℝ)-((j*m:ℕ)+(m:ℝ)*u))*h (n*m) = ((i:ℝ)-j-u)/n := by
    unfold h; push_cast; field_simp <;> ring

  rwa [ha] at hh

end CW3.Approx
