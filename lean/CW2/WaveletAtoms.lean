import CW2.Wavelet
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace CW2.Dyadic

def hat (z : ℝ) := max 0 (1-|z|)
def psiL (z : ℝ) := hat (z-1) - hat (z-2)
def psiR (z : ℝ) := hat (z-2) - hat (z-3)

theorem hat_neg {z : ℝ} (hz : z ≤ -1) : hat z = 0 := by
  simp only [hat, abs_of_nonpos (by linarith : z ≤ 0)]
  exact max_eq_left (by linarith)

theorem hat_pos {z : ℝ} (hz : 1 ≤ z) : hat z = 0 := by
  simp only [hat, abs_of_nonneg (by linarith : 0 ≤ z)]
  exact max_eq_left (by linarith)

theorem hat_up {z : ℝ} (h : -1 ≤ z) (h' : z ≤ 0) : hat z = 1+z := by
  simp only [hat,abs_of_nonpos h', sub_neg_eq_add, max_eq_right (by linarith : 0 ≤ 1+z)]

theorem hat_down {z : ℝ} (h : 0 ≤ z) (h' : z ≤ 1) : hat z = 1-z := by
  simp only [hat,abs_of_nonneg h, max_eq_right (by linarith : 0 ≤ 1-z)]

theorem psi_cell (j : ℕ) (hj : j < 4) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    psiL (j+t) = atomL j t ∧ psiR (j+t) = atomR j t := by
  interval_cases j <;> norm_num [psiL,psiR,atomL,atomR] <;>
    repeat' first
      | rw [hat_neg (by linarith)]
      | rw [hat_pos (by linarith)]
      | rw [hat_up (by linarith) (by linarith)]
      | rw [hat_down (by linarith) (by linarith)]
  all_goals (try constructor) <;> ring

theorem psi_vanish {z : ℝ} (hz : z ≤ 0 ∨ 4 ≤ z) : psiL z = 0 ∧ psiR z = 0 := by
  rcases hz with hz | hz
  · simp [psiL,psiR,hat_neg (show z-1 ≤ -1 by linarith),hat_neg (show z-2 ≤ -1 by linarith),
      hat_neg (show z-3 ≤ -1 by linarith)]
  · simp [psiL,psiR,hat_pos (show 1 ≤ z-1 by linarith),hat_pos (show 1 ≤ z-2 by linarith),
      hat_pos (show 1 ≤ z-3 by linarith)]

def planeSum (m : ℕ) (u w : ℕ → ℝ) (z : ℝ) :=
  ∑ k ∈ Finset.range m, (u k*psiL (z-4*k) + w k*psiR (z-4*k))

/-- At most one four-cell block contributes, including at all cell endpoints. -/
theorem planeSum_cell {m i : ℕ} (hi : i < 4*m) (u w : ℕ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    planeSum m u w (i+t) =
      u (i/4)*atomL (i%4) t + w (i/4)*atomR (i%4) t := by
  unfold planeSum
  rw [Finset.sum_eq_single (i/4)]
  · have hd : (i:ℝ) = 4*((i/4:ℕ):ℝ) + (i%4:ℕ) := by exact_mod_cast (show i = 4*(i/4)+i%4 by omega)
    have hz : (i:ℝ)+t-4*((i/4:ℕ):ℝ) = (i%4:ℕ)+t := by linarith
    obtain ⟨h₁,h₂⟩ := psi_cell (i%4) (by omega) ht ht'
    rw [hz,h₁,h₂]
  · intro k _ hki
    have hz : (i:ℝ)+t-4*(k:ℝ) ≤ 0 ∨ 4 ≤ (i:ℝ)+t-4*(k:ℝ) := by
      rcases lt_or_gt_of_ne hki with hl | hg
      · right
        have h : 4*(k:ℝ)+4 ≤ i := by exact_mod_cast (show 4*k+4≤i by omega)
        linarith
      · left
        have h : (i:ℝ)+1 ≤ 4*(k:ℝ) := by exact_mod_cast (show i+1≤4*k by omega)
        linarith
    obtain ⟨hl,hr⟩ := psi_vanish hz
    simp [hl,hr]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim


def shiftedHat (c x : ℝ) := hat (x-(c+1/2))

theorem atomL_as_shifts (x : ℝ) :
    shiftedHat 1 (x+1/2) - shiftedHat 1 (x-1/2) = psiL x := by
  unfold shiftedHat psiL
  congr 1 <;> congr 1 <;> ring

theorem atomR_as_shifts (x : ℝ) :
    shiftedHat 2 (x+1/2) - shiftedHat 2 (x-1/2) = psiR x := by
  unfold shiftedHat psiR
  congr 1 <;> congr 1 <;> ring

theorem plane_bits (m r : ℕ) (h z : ℝ) (v : ℕ → ℝ) :
    planeSum m (fun k => quant (radius h r) (cL v k) (nbits r))
         (fun k => quant (radius h r) (cR v k) (nbits r)) z =
    ∑ j ∈ Finset.range (nbits r), (radius h r/(2:ℝ)^(j+1)) *
      planeSum m (fun k => polarity (residue (radius h r) (cL v k) j))
                 (fun k => polarity (residue (radius h r) (cR v k) j)) z := by
  unfold planeSum
  simp only [quant_expansion,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end CW2.Dyadic
