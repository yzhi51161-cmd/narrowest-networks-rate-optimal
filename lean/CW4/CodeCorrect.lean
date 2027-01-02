import CW4.Upper
import CW4.Profiles
import CW4.Stagger

/-! Correctness of the three-code register scheme, allowing arbitrary
extensions of the three readout profiles beyond the prescribed strip. -/
noncomputable section
namespace CW4.Upper

/-- Register value with grid coordinate s and message r. -/
def coded (g : ℝ→ℝ) (r s : ℝ) : ℝ := (s-g s)+r

theorem coded_bound {U ω r : ℝ} {g : ℝ→ℝ}
    (hg : ∀ x, |x|≤U → g x = roundResid ω x) (h0 : 0<ω) (h1 : ω<1/2)
    (hr : |r|≤2/5) (s : ℝ) (hs : |s|≤U-2) : |coded g r s| ≤ U-1 := by
  have hg' := roundResid_bound h0 h1 s
  rw [←hg s (by linarith)] at hg'
  unfold coded
  linarith [abs_sub s (g s),abs_add_le (s-g s) r]

theorem coded_good {U ω r : ℝ} {g : ℝ→ℝ}
    (hg : ∀ x, |x|≤U → g x = roundResid ω x) (h0 : 0<ω) (h1 : ω<1/2)
    (s : ℝ) (hs : |s|≤U) (hh : ω ≤ gridDist (s-1/2)) : Good (coded g r s) r := by
  obtain ⟨k,hk⟩ := roundResid_exact h0 h1 s hh
  exact ⟨k,by rw [coded,hg s hs,hk]⟩

theorem coded_coarse {U ω r h : ℝ} {g : ℝ→ℝ}
    (hg : ∀ x, |x|≤U → g x = roundResid ω x) (h0 : 0<ω) (h1 : ω<1/2)
    (hr : |r|≤2/5) (hh : 0<h) (p γ : ℝ) (hs : |p/h-γ|≤U) :
    |h*(coded g r (p/h-γ)+γ)-p| ≤ h := by
  apply encode_error h p γ _ r hh _ hr
  rw [sub_sub_cancel_left,hg _ hs,abs_neg]
  exact roundResid_bound h0 h1 _

theorem grid_shift (v β : ℝ) : gridDist (v-(β-1/2)-1/2) = gridDist (v-β) := by
  congr 1; ring

/-- If all three grid arguments lie two units inside the strip and their
bad transition bands are pairwise disjoint at this parameter, the exact
finite-window extensions recover the message. -/
theorem decode_codes {g d φ : ℝ→ℝ} {U ω r : ℝ}
    (hg : ∀ x, |x|≤U → g x = roundResid ω x)
    (hd : ∀ x, |x|≤U → d x = readD x)
    (hφ : ∀ x, |x|≤U → φ x = readPhi x)
    (h0 : 0<ω) (h1 : ω<1/2) (hr0 : 0≤r) (hr1 : r≤2/5)
    (x y z : ℝ) (hx : |x|≤U-2) (hy : |y|≤U-2) (hz : |z|≤U-2)
    (h : (ω≤gridDist (x-1/2) ∨ ω≤gridDist (y-1/2)) ∧
      (ω≤gridDist (x-1/2) ∨ ω≤gridDist (z-1/2)) ∧
      (ω≤gridDist (y-1/2) ∨ ω≤gridDist (z-1/2))) :
    decode d φ (coded g r x) (coded g r y) (coded g r z) = r := by
  let c := coded g r
  have hrg : |r|≤2/5 := by simpa [abs_of_nonneg hr0] using hr1
  have hcx : |c x|≤U-1 := coded_bound hg h0 h1 hrg _ hx
  have hcy : |c y|≤U-1 := coded_bound hg h0 h1 hrg _ hy
  have hcz : |c z|≤U-1 := coded_bound hg h0 h1 hrg _ hz
  have HD (t : ℝ) : 0 ≤ readD t ∧ readD t≤1/2 := by
    rw [readD_eq_norm]; exact gridDist_bound _
  have hg₁ : (Good (c y) r ∧ Good (c z) r) ∨ (Good (c x) r ∧ (Good (c y) r ∨ Good (c z) r)) := by
    have g₁ := coded_good (r:=r) hg h0 h1 x (by linarith)
    have g₂ := coded_good (r:=r) hg h0 h1 y (by linarith)
    have g₃ := coded_good (r:=r) hg h0 h1 z (by linarith)
    change (Good (coded g r y) r ∧ Good (coded g r z) r) ∨ _
    dsimp only [c] at *
    tauto
  have he := decode_two_good readD readPhi (c x) (c y) (c z) r hr0 hr1 HD
    (fun t ht => by rw [readD_eq_norm]; exact gridDist_eq_of_good ht hr0 (by linarith))
    readPhi_int readPhi_neg readPhi_pos hg₁
  change decode d φ (c x) (c y) (c z) = r
  rw [←he]
  simp only [decode]
  rw [hd _ (by linarith : |c y|≤U),hd _ (by linarith : |c z|≤U)]
  have H (t : ℝ) (ht : 0≤t) (ht' : t≤1/2) : |c x-t|≤U := by
    have hh := abs_sub (c x) t
    rw [abs_of_nonneg ht] at hh
    linarith
  rw [hφ _ (H _ (le_min (HD _).1 (HD _).1) ((min_le_left _ _).trans (HD _).2)),
    hφ _ (H _ ((HD _).1.trans (le_max_left _ _)) (max_le (HD _).2 (HD _).2))]

end CW4.Upper
