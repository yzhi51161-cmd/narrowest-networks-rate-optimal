import CW2.GroupDepthList
import CW2.GroupTableDepth

namespace CW2.GroupDepth
open CW2.Depth

/-- One more address bit is charged once per pass, not once per data digit. -/
theorem otherCost_shift (s d r k : ℕ) :
    otherCost (s+d) r k=otherCost s r k+4*d*passCount r k := by
  induction k generalizing r with
  | zero => simp [otherCost,passCount]; ring
  | succ k ih => simp only [otherCost,passCount,ih]; ring

theorem groupBudget_shift (s d R : ℕ) :
    groupBudget (s+d) R=groupBudget s R+4*d*passCount 0 R := by
  unfold groupBudget
  rw [otherCost_shift]; ring

/-- For R≥12, even four additional layers per pass fit within 2^R total. -/
theorem four_count_tail (R : ℕ) (hR : 12 ≤ R) : 4*passCount 0 R ≤ 2^R := by
  have hc := count_bound 0 R
  simp only [mul_zero,zero_add] at hc
  have hmul := Nat.mul_le_mul_left 4 hc
  have he : 4*((R+1)*(8*R+24))=32*(R+1)*(R+3) := by ring
  rw [he] at hmul
  have hpoly (R : ℕ) (hR : 12 ≤ R) : 32*(R+1)*(R+3) ≤ 3*2^R := by
    induction R with
    | zero => omega
    | succ R ih =>
      by_cases h : R < 12
      · have h' : R=11 := by omega
        subst R; decide
      · have hi := ih (by omega)
        have he : 32*(R+1+1)*(R+1+3) ≤ 2*(32*(R+1)*(R+3)) := by
          obtain ⟨t,ht⟩ : ∃ t : ℕ,R=t+12 := ⟨R-12,by omega⟩
          subst R
          nlinarith [Nat.zero_le t,Nat.zero_le (t*t)]
        rw [pow_succ]
        omega
  have hp := hpoly R hR
  omega

/-- All-depth reader budget for seven groups and s≤R+7, with the original
signed static correction (not the optional periodic static optimization). -/
theorem groupBudget_le105 (s R : ℕ) (hs : s ≤ R+7) : groupBudget s R ≤ 780*2^R := by
  apply (groupBudget_mono s (R+7) R hs).trans
  by_cases h : 12 ≤ R
  · rw [show R+7=R+6+1 by omega,groupBudget_shift]
    have h1 := groupBudget_large (R+6) R le_rfl h
    have h2 := four_count_tail R h
    omega
  · have hR : R < 12 := by omega
    interval_cases R <;> decide

theorem groupActual_le105 (s R : ℕ) (hs : s ≤ R+7) : groupActual s R ≤ 780*2^R := by
  rw [groupActual_eq]
  exact groupBudget_le105 s R hs

end CW2.GroupDepth

namespace CW2.GroupTable
open CW2.GroupDepth

theorem table_budget105 (h : ℝ) (R s : ℕ) (rows : ℕ→ℕ→ℝ) (hs : s ≤ R+7) :
    ((List.range 7).map fun g => ((group h R 0 rows g).map (passCharge s)).sum).sum+
      28*(2^R-1)+12*2^R ≤ 780*2^R := by
  simpa only [groupCharge_eq,groupActual] using groupActual_le105 s R hs

end CW2.GroupTable
