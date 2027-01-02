import CW3.RowBounds
import CW3.UnfoldMask

noncomputable section
namespace CW3.DM
open Set

def amp (z : ℝ) := 6*(z-1/2)+1/2

theorem plain_unit (K : ℕ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (CW4.tent^[K]) z ∈ Icc (0:ℝ) 1 := by
  induction K generalizing z with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (CW4.tent_unit hz)

theorem true_decoder {m : ℕ} {w : List Event} (hw : w.map Prod.snd = rowOps m)
    (hm : 1 ≤ m) {c t Z : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hY : |Z-t-1/2| + |c|/4*(5*(m-1:ℕ)) ≤ 21/8) :
    let z := pack (w.map Prod.fst) (Z-t)
    let p := Z-amp ((CW4.tent^[(rowOps m).length]) z)
    p=t ∧ p+amp (scan c p (rowOps m) z) = Z+signal t c w := by
  dsimp only
  have he : (rowOps m).length = (w.map Prod.fst).length := by rw [←hw];simp
  have hY' : |Z-t-1/2|+budget c w ≤ 21/8 := by rwa [budget_row hw]
  have h0 := plain_pack (w.map Prod.fst) (Y:=Z-t) (by linarith [budget_nonneg c w])
  have hp : Z-amp ((CW4.tent^[(rowOps m).length]) (pack (w.map Prod.fst) (Z-t))) = t := by
    rw [he,h0,amp]; ring
  rw [hp]
  have hV : ∀ e ∈ w, e.2.v ∈ Icc (0:ℝ) 1 := by
    intro e he
    apply rowOps_valid hm
    rw [←hw]
    exact List.mem_map_of_mem he
  have h1 := scan_pack w ht hV hY'
  rw [hw] at h1
  rw [h1,amp]; constructor <;> ring

/-- Exact common-start cancellation followed by the phase-relative bound required
by the clipping pass. The sole numeric condition is 46 ≤ n. -/
theorem collar_decoder {n m : ℕ} (hn : 46 ≤ n) (hm : 1 ≤ m) {Z z c : ℝ}
    (j : ℕ) (hZ₀ : -11/10 ≤ Z) (hZ₁ : Z ≤ 31/10) (hz : z ∈ Icc (0:ℝ) 1)
    (hc : |c| * (m:ℝ) ≤ 1/(2*(n:ℝ)^2)) :
    let p := Z-amp ((CW4.tent^[(rowOps m).length]) z)
    let Q := p+amp (scan c p (rowOps m) z)
    2*(n:ℝ)*|Q-Z| ≤ Unfold.phase j (DecNet.psi p)/2 := by
  dsimp only
  let p := Z-amp ((CW4.tent^[(rowOps m).length]) z)
  let Q := p+amp (scan c p (rowOps m) z)
  change 2*(n:ℝ)*|Q-Z| ≤ Unfold.phase j (DecNet.psi p)/2
  obtain ⟨hl,hr⟩ := plain_unit (rowOps m).length hz
  have hlo : -(23/5:ℝ) ≤ p := by dsimp [p,amp]; linarith
  have hhi : p ≤ 28/5 := by dsimp [p,amp]; linarith
  have hN : (46:ℝ) ≤ n := by exact_mod_cast hn
  have hNp : (0:ℝ)<n := by linarith
  let d := min |p| |1-p|
  have hd : 0 ≤ d := le_min (abs_nonneg _) (abs_nonneg _)
  have hq : |Q-Z| ≤ |c| * (5*((m:ℝ)-1)/2)*d := by
    have he : Q-Z = 6*(scan c p (rowOps m) z-(CW4.tent^[(rowOps m).length]) z) := by
      dsimp [Q,p,amp]; ring
    rw [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    exact transition_mass m hm c p z
  have hC' := (le_div_iff₀ (by positivity : 0<2*(n:ℝ)^2)).mp hc
  have hK : 2*(n:ℝ)* (|c| *(5*((m:ℝ)-1)/2)) *(46/5) ≤ 1/2 := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hcm : 0 ≤ |c| *(m:ℝ) := by positivity
    have hnn : (n:ℝ)*46 ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hN) hNp.le]
    have hh := mul_le_mul_of_nonneg_left hnn hcm
    nlinarith [mul_nonneg hNp.le (abs_nonneg c)]
  have hZ : 2*(n:ℝ)*|Q-Z| ≤ 2*(n:ℝ)*(|c| *(5*((m:ℝ)-1)/2))*d := by
    convert mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*(n:ℝ)) using 1; ring
  have hA : 0 ≤ 2*(n:ℝ)*(|c| *(5*((m:ℝ)-1)/2)) := by
    have H : (1:ℝ) ≤ m := by exact_mod_cast hm
    have H' := sub_nonneg.mpr H
    positivity
  have H (x : ℝ) (hx : 0 ≤ x) (hdx : d ≤ (46/5)*x) : 2*(n:ℝ)*|Q-Z| ≤ x/2 := by
    refine hZ.trans ((mul_le_mul_of_nonneg_left hdx hA).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right hK hx]
  exact H _ (Unfold.phase_mem j (Unfold.psi_mem p)).1 (Unfold.psi_dist hlo hhi j)

end CW3.DM
