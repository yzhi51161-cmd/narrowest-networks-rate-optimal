import CW2.WideCode
import CW2.Layout
import CW2.CodeSwitchRows
import CW2.Table

noncomputable section
namespace CW2.Grouped
open CW2.Readout

def codes (B : ℝ) (hB : 8 ≤ B) (s : ℕ) (groups : ℕ→List CellPass) (g i : ℕ) :=
  wideCode B hB s i (Table.wordData (groups g) i)

theorem codeBank_exists {α : ℝ} (ha : 0 < α) (hb : α <1) (s m : ℕ)
    (hs : 0 < s) (hm : m+1 ≤ 2^s) (groups : ℕ→List CellPass) :
    ∃ B : ℝ, ∃ hB : 8 ≤ B, ∃ d0 : ℝ, 0 < d0 ∧
    (∀ i < m,d0 ≤ pack (address s (i+1)) 0-pack (address s i) 0) ∧
    (∀ g i, i ≤ m → |codes B hB s groups g i-pack (address s i) 0| ≤ ((1-α)*d0/16)/4) ∧
    (∀ g i, i < m → codes B hB s groups g i < codes B hB s groups g (i+1)) := by
  let Q : ℕ→ℝ := fun i => pack (address s i) 0
  have hQ : ∀ i < m,Q i < Q (i+1) := by
    intro i hi
    exact address_strict s i (i+1) (by omega) (by omega) 0 0 (by norm_num) (by norm_num)
  obtain ⟨d0,hd,_,hgap⟩ := choose_row_slope (P:=1) (margin:=1) (by norm_num) (by norm_num) Q m hQ
  let t := (1-α)*d0/64
  have ht : 0 < t := by dsimp [t]; exact div_pos (mul_pos (by linarith) hd) (by norm_num)
  let B := 8+(8/7:ℝ)/t
  have hB : 8 ≤ B := by dsimp [B]; linarith [div_nonneg (by norm_num : 0 ≤(8/7:ℝ)) ht.le]
  have hclose (g i : ℕ) : |codes B hB s groups g i-Q i| ≤ t := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
    have hh := wideCode_close B hB k i (Table.wordData (groups g) i)
    apply hh.trans
    have hpow : 1 ≤ (8:ℝ)^k := one_le_pow₀ (by norm_num)
    have hBp : 0 < B := lt_of_lt_of_le (by norm_num) hB
    apply (div_le_iff₀ (by positivity)).mpr
    have hmul : (8/7:ℝ) ≤ t*B := by dsimp [B]; field_simp [ht.ne']; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ t*B by positivity)]
  refine ⟨B,hB,d0,hd,?_,?_,?_⟩
  · intro i hi
    have h := hgap i hi
    dsimp [Q] at h ⊢
    linarith
  · intro g i hi
    have h := hclose g i
    dsimp [t,Q] at h
    convert h using 1 <;> ring
  · intro g i hi
    have h1 := abs_le.mp (hclose g i)
    have h2 := abs_le.mp (hclose g (i+1))
    have hg := hgap i hi
    have ht' : 2*t < d0 := by dsimp [t]; nlinarith
    linarith

end CW2.Grouped
