import CW3.Unfold
import CW3.Front
import CW3.DecoderRows

noncomputable section
namespace CW3.Unfold

theorem phase_front (j : ℕ) (u : ℝ) : phase j u = Front.phase j u := by
  induction j with
  | zero => simp [phase,Front.phase]
  | succ j ih =>
    rw [phase,ih]; unfold Front.phase
    by_cases e : j%2=0
    · rw [if_pos e,if_neg (by omega)]
    · rw [if_neg e,if_pos (by omega)]; ring

theorem psi_mem (p : ℝ) : DecNet.psi p ∈ Set.Icc (0:ℝ) 1 := by
  rw [DecNet.psi_spec]; split_ifs <;> constructor <;> linarith

theorem psi_on {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) : DecNet.psi p=p := by
  obtain ⟨hl,hu⟩ := hp; rw [DecNet.psi_spec]; split_ifs <;> linarith

/-- The original four-knot fold transfers endpoint distance to either physical
phase, without ever requiring the invalid decoder input itself to be a bit code. -/
theorem psi_dist {p : ℝ} (h0 : -(23/5:ℝ) ≤ p) (h1 : p ≤ 28/5) (j : ℕ) :
    min |p| |1-p| ≤ (46/5)*phase j (DecNet.psi p) := by
  have ha := min_le_left |p| |1-p|
  have hb := min_le_right |p| |1-p|
  have hh : ∀ v : ℝ, ∀ E : ℝ, E ≤ (46/5)*v → E ≤ (46/5)*(1-v) → E ≤ (46/5)*phase j v := by
    intro v E h k; rw [phase_front,Front.phase]; split_ifs <;> assumption
  apply hh
  · rw [DecNet.psi_spec]; split_ifs with a b c d
    · apply ha.trans; rw [abs_of_nonpos (by linarith : p≤0)]; linarith
    · apply ha.trans; rw [abs_of_nonpos b]; linarith
    · apply ha.trans; rw [abs_of_nonneg (by linarith : 0≤p)]; linarith
    · apply hb.trans; rw [abs_of_nonpos (by linarith : 1-p≤0)]; linarith
    · apply hb.trans; rw [abs_of_nonpos (by linarith : 1-p≤0)]; linarith
  · rw [DecNet.psi_spec]; split_ifs with a b c d
    · apply ha.trans; rw [abs_of_nonpos (by linarith : p≤0)]; linarith
    · apply ha.trans; rw [abs_of_nonpos b]; linarith
    · apply hb.trans; rw [abs_of_nonneg (by linarith : 0≤1-p)]; linarith
    · apply hb.trans; rw [abs_of_nonpos (by linarith : 1-p≤0)]; linarith
    · apply hb.trans; rw [abs_of_nonpos (by linarith : 1-p≤0)]; linarith

end CW3.Unfold
