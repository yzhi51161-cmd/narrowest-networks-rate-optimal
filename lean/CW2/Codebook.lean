import CW2.Readout

namespace CW2.Readout

noncomputable def fixed (b : Bool) : Digit := ⟨b,8,by norm_num⟩
noncomputable def address : ℕ → ℕ → List Digit
  | 0,_ => []
  | s+1,i => if i<2^s then fixed false :: address s i
             else fixed true :: address s (i-2^s)

theorem address_length (s i : ℕ) : (address s i).length=s := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih => simp only [address]; split <;> simp [ih]

theorem address_bases (s i : ℕ) :
    (address s i).map Digit.base = List.replicate s (8:ℝ) := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih => simp only [address]; split <;> simp [ih,fixed,List.replicate_succ]

/-- Numeric row order is retained for every bounded data tail, independently of that tail. -/
theorem address_strict (s i j : ℕ) (hij : i<j) (hj : j<2^s) (u v : ℝ)
    (hu : |u|≤(3:ℝ)/2) (hv : |v|≤(3:ℝ)/2) :
    pack (address s i) u < pack (address s j) v := by
  induction s generalizing i j with
  | zero => simp only [pow_zero] at hj; omega
  | succ s ih =>
    rw [pow_succ] at hj
    by_cases hi' : i<2^s
    · by_cases hj' : j<2^s
      · simp only [address,hi',hj',if_true,pack,fixed,sign,Bool.false_eq_true,if_false]
        linarith [ih i j hij hj']
      · simp only [address,hi',hj',if_true,if_false,pack,fixed,sign,Bool.false_eq_true]
        have hi := abs_le.mp (pack_bounded (address s i) (by norm_num : (8:ℝ)/7 ≤ 3/2) hu)
        have hh := abs_le.mp (pack_bounded (address s (j-2^s)) (by norm_num : (8:ℝ)/7 ≤ 3/2) hv)
        linarith
    · have hj' : ¬ j<2^s := by omega
      simp only [address,hi',hj',if_false,pack,fixed,sign,if_true]
      have h := ih (i-2^s) (j-2^s) (by omega) (by omega)
      linarith

noncomputable def code (s i : ℕ) (data : List Bool) : ℝ :=
  pack (address s i) (pack (data.map fixed) 0)

theorem code_strict (s i j : ℕ) (hij : i<j) (hj : j<2^s) (a b : List Bool) :
    code s i a < code s j b := by
  apply address_strict s i j hij hj
  all_goals exact pack_bounded _ (by norm_num) (by norm_num)

theorem data_bases (bits : List Bool) :
    (bits.map fixed).map Digit.base = List.replicate bits.length (8:ℝ) := by
  induction bits with
  | nil => rfl
  | cons b l ih => simp [fixed,ih,List.replicate_succ]

theorem code_at_bit (s i : ℕ) (before after : List Bool) (b : Bool) :
    code s i (before++b::after) =
    pack (address s i ++ before.map fixed)
      (sign (fixed b) + pack (after.map fixed) 0 / (fixed b).base) := by
  simp [code,List.map_append,pack_append,pack]


end CW2.Readout
