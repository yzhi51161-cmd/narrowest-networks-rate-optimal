import CW3.RowScale
import CW3.Unfold

noncomputable section
namespace CW3.Approx
open Set

def gain (n:ℕ) : ℝ := 2*n
def eps (n m : ℕ) : ℝ := eta (n*m)/10000

theorem num_gap {n m : ℕ} (hn : 46 ≤ n) (hm : 2 ≤ m) :
    0 < gain n ∧ 0 < eps n m ∧ h (n*m) ≤ 1/4 ∧ gain n*eps n m ≤ 1/100 ∧
    gain n*(23/(2*(n:ℝ)^2)) ≤ 1/2 := by
  have hN : (46:ℝ) ≤ n := by exact_mod_cast hn
  have hM : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0:ℝ) < n := by linarith
  have hm0 : (0:ℝ) < m := by linarith
  have hnm : 4 ≤ (n:ℝ)*m := by nlinarith [mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hM)]
  have hh : h (n*m) ≤ 1/4 := by
    unfold h; push_cast; apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; linarith
  have hpos := h_pos (M:=n*m) (Nat.mul_pos (by omega) (by omega))
  have he : gain n*eps n m = 2*h (n*m)/((m:ℝ)*10000) := by
    unfold eps gain eta h; push_cast; field_simp
  refine ⟨by unfold gain; positivity, by unfold eps eta; positivity,hh,?_,?_⟩
  · rw [he,div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · unfold gain
    field_simp
    nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hN)]

private theorem scaled_gap {s n H R : ℝ} (hn:0<n) (h : (1-H/2)*(s/n) ≤ R) :
    (2-H)*s ≤ (2*n)*R := by
  rw [← mul_div_assoc] at h
  have ht := (div_le_iff₀ hn).mp h
  linarith only [ht]

/-- A left or right endpoint displacement is bilinearly interpolated: the lower
bound loses only E*u, the upper bound only E*(1-u). This matters for a point
arbitrarily close to the adjacent boundary. -/
theorem good_run {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m j : ℕ}
    (hn : 46 ≤ n) (hm : 2 ≤ m) (hj : j < n) {q u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hql : -(eps n m)*u ≤ q-row f n m j u)
    (hqu : q-row f n m j u ≤ eps n m*(1-u)) :
    Unfold.run (gain n) (coarse f n m) (q,Unfold.phase j u) (n-1) = (q,(j:ℝ)+u) := by
  obtain ⟨hg,he,hh,hgE,_⟩ := num_gap hn hm
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnu := mul_nonneg hg.le he.le
  apply Unfold.main_row _ _ _ _ (by omega) hg hu
  · intro i hi
    have hgap := scaled_gap hN (row_gap_left hf (n:=n) (m:=m) (j:=j) (by omega) (by omega) (i:=i+1) (by omega) hj hu)
    let s := (j:ℝ)+u-(i+1)
    have hsu : u ≤ s := by
      dsimp [s]; have hij : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
      linarith
    have hs : 0 ≤ s := hu.1.trans hsu
    have hbig := mul_le_mul_of_nonneg_left hql hg.le
    have hsl : s ≤ (2-h (n*m))*s-gain n*eps n m*u := by
      nlinarith [mul_nonneg hs (show 0 ≤ 1-h (n*m)-gain n*eps n m by linarith),
        mul_nonneg hnu (sub_nonneg.mpr hsu)]
    dsimp [s] at hsl
    push_cast at hgap
    unfold gain at hsl hbig ⊢
    linarith only [hgap,hbig,hsl]
  · intro i hji hi
    have hgap := scaled_gap hN (row_gap_right hf (n:=n) (m:=m) (j:=j) (by omega) (by omega) (i:=i+1)
      (by omega) (by omega) hu)
    let s := ((i:ℝ)+1)-(j:ℝ)-u
    have hsu : 1-u ≤ s := by
      dsimp [s]; have hij : (j:ℝ) ≤ i := by exact_mod_cast hji
      linarith
    have hs : 0 ≤ s := (sub_nonneg.mpr hu.2).trans hsu
    have hbig := mul_le_mul_of_nonneg_left hqu hg.le
    have hsl : s ≤ (2-h (n*m))*s-gain n*eps n m*(1-u) := by
      nlinarith [mul_nonneg hs (show 0 ≤ 1-h (n*m)-gain n*eps n m by linarith),
        mul_nonneg hnu (sub_nonneg.mpr hsu)]
    dsimp [s] at hsl
    push_cast at hgap
    unfold gain at hsl hbig ⊢
    linarith only [hgap,hbig,hsl]

/-- Given the phase-sensitive address bound at the active collar, all earlier and
later collars are rigorously inactive and the two residual errors are explicit. -/
theorem collar_run {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m j : ℕ}
    (hn : 46 ≤ n) (hm : 2 ≤ m) (hj : j+1 < n) {q t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1)
    (hcenter : |gain n*(q-coarse f n m (j+1))| ≤ Unfold.phase (j+1) t/2+gain n*eps n m) :
    |(Unfold.run (gain n) (coarse f n m) (q,t) (n-1)).1-coarse f n m (j+1)| ≤ 2*eps n m ∧
    |(Unfold.run (gain n) (coarse f n m) (q,t) (n-1)).2-((j:ℝ)+1)| ≤ 2*gain n*eps n m := by
  obtain ⟨hg,he,hh,hgE,_⟩ := num_gap hn hm
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  refine Unfold.transition _ _ _ _ (by omega) hg he.le ht (by linarith) ?_ hcenter ?_
  · intro i hi
    have hgap := scaled_gap hN (coarse_gap hf (n:=n) (m:=m) (by omega) (by omega) (i:=i+1) (j:=j+1) (by omega) (by omega))
    have hs : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
    have hup := (Unfold.phase_mem (j+1) ht).2
    obtain ⟨lo,_⟩ := abs_le.mp hcenter
    have hprod := mul_nonneg (show 0 ≤ 2-h (n*m) by linarith) (show 0 ≤ (j:ℝ)-i-1 by linarith)
    push_cast at hgap
    unfold gain at hcenter lo hgE ⊢
    linarith
  · intro i hji hin
    have hgap := scaled_gap hN (coarse_gap hf (n:=n) (m:=m) (by omega) (by omega) (i:=j+1) (j:=i+1) (by omega) (by omega))
    have hs : (j:ℝ)+1 ≤ i := by exact_mod_cast hji
    have hprod:= mul_nonneg (show 0 ≤ 1-h (n*m) by linarith) (show 0 ≤ (i:ℝ)-j-1 by linarith)
    push_cast at hgap
    unfold gain at hgE ⊢
    linarith

end CW3.Approx
