import Mathlib

/-! Exact real-valued decoder, en/decoding estimates and the depth rescaling.
    The decoder is specified only where at least two registers have the correct
    fractional part; it is not a general formula for the median. -/
namespace CW4
namespace Upper

noncomputable section

/-- A code is good when it is the desired reading plus an arbitrary integer. -/
def Good (a r : ℝ) : Prop := ∃ n : ℤ, a = (n : ℝ) + r

/-- The ideal straight-line program on the three carrier registers. -/
def decode (d φ : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  let l := min (d b) (d c)
  let u := max (d b) (d c)
  l + φ (a-l) - φ (a-u)

/-- Only the indicated two pieces of the periodic readout can survive at a good first carrier. -/
theorem decode_two_good (d φ : ℝ → ℝ) (a b c r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 2/5)
    (hd : ∀ x, 0 ≤ d x ∧ d x ≤ 1/2)
    (hgood : ∀ x, Good x r → d x = r)
    (hperiod : ∀ (n : ℤ) (x : ℝ), φ ((n : ℝ) + x) = φ x)
    (hneg : ∀ x, -(1/2:ℝ) ≤ x → x ≤ 0 → φ x = 0)
    (hpos : ∀ x, 0 ≤ x → x ≤ 2/5 → φ x = x)
    (h : (Good b r ∧ Good c r) ∨
         (Good a r ∧ (Good b r ∨ Good c r))) :
    decode d φ a b c = r := by
  unfold decode
  rcases h with ⟨hb, hc⟩ | ⟨ha, hbc⟩
  · rw [hgood _ hb, hgood _ hc, min_self, max_self]
    ring
  · rcases ha with ⟨n, rfl⟩
    have hshift (v : ℝ) : φ ((n : ℝ) + r - v) = φ (r-v) := by
      rw [add_sub_assoc, hperiod]
    simp only [hshift]
    have hzero : φ 0 = 0 := hpos _ le_rfl (by norm_num)
    have H (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1/2) :
        min r s + φ (r - min r s) - φ (r - max r s) = r := by
      rcases le_total r s with hrs | hsr
      · rw [min_eq_left hrs, max_eq_right hrs, sub_self, hzero,
          hneg _ (by linarith [hs.2]) (by linarith)]
        ring
      · rw [min_eq_right hsr, max_eq_left hsr, sub_self, hzero,
          hpos _ (by linarith) (by linarith [hs.1])]
        ring
    rcases hbc with hb | hc
    · rw [hgood _ hb]
      exact H _ (hd c)
    · rw [hgood _ hc, min_comm, max_comm]
      exact H _ (hd b)

/-- Nearest-grid uncertainty moves a coarse physical output by less than a mesh. -/
theorem encode_error (h p γ q r : ℝ) (hh : 0 < h)
    (hq : |q - (p/h-γ)| ≤ 1/2) (hr : |r| ≤ 2/5) :
    |h * ((q+r)+γ) - p| ≤ h := by
  have heq : h*((q+r)+γ) - p = h*((q-(p/h-γ))+r) := by
    field_simp [ne_of_gt hh]
    <;> ring
  rw [heq, abs_mul, abs_of_pos hh]
  have htr := abs_add_le (q-(p/h-γ)) r
  have hs : |q-(p/h-γ)+r| ≤ 1 := by linarith
  simpa using mul_le_mul_of_nonneg_left hs hh.le

/-- The tiny-displacement argument for a dirty register: restore exactly at the
    ideal level, not merely on states where the register was originally zero. -/
theorem borrow_restores (F δ w : ℝ) (hδ : δ ≠ 0) :
    ((δ*w+F)-F)/δ = w := by field_simp; ring

/-- After choosing the outer tolerance and allowable variation of H, the
    scratch coefficient may depend on the whole compact set's register bound. -/
theorem borrow_error (H : ℝ → ℝ) (K M δ ε : ℝ)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hbudget : K*(δ*M) ≤ ε)
    (hH : ∀ x y, |H x-H y| ≤ K*|x-y|)
    (w F : ℝ) (hw : |w| ≤ M) :
    |H (δ*w+F)-H F| ≤ ε := by
  calc
    |H (δ*w+F)-H F| ≤ K*|(δ*w+F)-F| := hH _ _
    _ = K*(δ*|w|) := by rw [add_sub_cancel_right, abs_mul, abs_of_nonneg hδ]
    _ ≤ K*(δ*M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hδ) hK
    _ ≤ ε := hbudget

/-- The recovered last register cancels the original parameter exactly. -/
theorem decoded_last (x p : ℝ) : x + 32*((1:ℝ)/4+(p-x)/32)-8 = p := by ring

/-- The margin for all scalar-premise calls can be bought by shrinking the
    input interval.  No C² extension through either endpoint is necessary. -/
theorem interior_parameter (t η : ℝ) (ht : 0 ≤ t ∧ t ≤ 1)
    (hη : 0 < η) (hη' : η < 1/2) :
    η ≤ η+(1-2*η)*t ∧ η+(1-2*η)*t ≤ 1-η ∧
      |(η+(1-2*η)*t)-t| ≤ η := by
  have a : 0 ≤ 1-2*η := by linarith
  have b : 0 ≤ η*t := mul_nonneg hη.le ht.1
  have c : η*t ≤ η*1 := mul_le_mul_of_nonneg_left ht.2 hη.le
  refine ⟨by linarith [mul_nonneg a ht.1], ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left ht.2 a]
  · apply abs_le.mpr
    constructor <;> linarith

end
end Upper
end CW4
