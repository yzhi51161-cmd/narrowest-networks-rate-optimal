import CW4.DecodeNet
import CW4.CodeCorrect

/-! One distance wave suffices; its nonperiodic affine part cancels.
If the first carrier is good, the remaining two distance readings bracket r.
If the first carrier is bad, those two readings coincide. -/
noncomputable section
namespace CW4.Upper

def distanceProfile (D : ℝ → ℝ) (v : ℝ) : ℝ := (v+D v)/2

theorem distanceProfile_ga {α : ℝ} {d : ℕ} {V : ℝ → ℝ}
    (hV : GlobalApprox α 2 d (planeShear V)) :
    GlobalApprox α 2 d (planeShear (distanceProfile V)) := by
  have h := sand2 hV (aff2 1 0 0 0 2 0) (aff2 1 0 0 (1/2) (1/2) 0)
  convert h using 1
  funext x i; fin_cases i <;> simp [Function.comp_apply,distanceProfile] <;> ring

theorem decode_distance_two_good (a b c r : ℝ) (hr0 : 0≤r) (hr1 : r≤1/2)
    (h : (Good b r ∧ Good c r) ∨ (Good a r ∧ (Good b r ∨ Good c r))) :
    decode readD (distanceProfile readD) a b c = r := by
  have hd (v : ℝ) : 0≤ readD v ∧ readD v ≤ 1/2 := by
    rw [readD_eq_norm]; exact gridDist_bound _
  have good (v : ℝ) (hv : Good v r) : readD v = r := by
    rw [readD_eq_norm]; exact gridDist_eq_of_good hv hr0 hr1
  rcases h with ⟨hb,hc⟩ | ⟨⟨n,ha⟩,hbc⟩
  · simp [decode, good b hb, good c hc]
  · subst a
    let l := min (readD b) (readD c)
    let u := max (readD b) (readD c)
    have h0 : 0 ≤ l := le_min (hd b).1 (hd c).1
    have h1 : u ≤ 1/2 := max_le (hd b).2 (hd c).2
    have hmid : l ≤ r ∧ r ≤ u := by
      rcases hbc with hb|hc
      · simpa [l,u,good b hb] using
          And.intro (min_le_left r (readD c)) (le_max_left r (readD c))
      · simpa [l,u,good c hc] using
          And.intro (min_le_right (readD b) r) (le_max_right (readD b) r)
    have ev (v : ℝ) (hvl : -(1/2:ℝ) ≤ r-v) (hvu : r-v ≤ 1/2) :
        readD ((n:ℝ)+r-v) = |r-v| := by
      rw [show (n:ℝ)+r-v=r-v+n by ring,readD_int,readD_center _ hvl hvu]
    change l + (((n:ℝ)+r-l)+readD ((n:ℝ)+r-l))/2 -
      (((n:ℝ)+r-u)+readD ((n:ℝ)+r-u))/2 = r
    rw [ev l (by linarith [hmid.1]) (by linarith),
        ev u (by linarith) (by linarith [hmid.2]),
        abs_of_nonneg (sub_nonneg.mpr hmid.1),abs_of_nonpos (sub_nonpos.mpr hmid.2)]
    ring

/-- Drop-in compact-strip correctness with one profile instead of the old
    sum of translated waves. The same conclusion is reached for any globally
    approximable extension of the finite-window distance profile. -/
theorem decode_codes_distance {g d : ℝ→ℝ} {U ω r : ℝ}
    (hg : ∀ x, |x|≤U → g x = roundResid ω x)
    (hd : ∀ x, |x|≤U → d x = readD x)
    (h0 : 0<ω) (h1 : ω<1/2) (hr0 : 0≤r) (hr1 : r≤2/5)
    (x y z : ℝ) (hx : |x|≤U-2) (hy : |y|≤U-2) (hz : |z|≤U-2)
    (h : (ω≤gridDist (x-1/2) ∨ ω≤gridDist (y-1/2)) ∧
      (ω≤gridDist (x-1/2) ∨ ω≤gridDist (z-1/2)) ∧
      (ω≤gridDist (y-1/2) ∨ ω≤gridDist (z-1/2))) :
    decode d (distanceProfile d) (coded g r x) (coded g r y) (coded g r z) = r := by
  let c := coded g r
  have hr : |r|≤2/5 := by simpa [abs_of_nonneg hr0] using hr1
  have hcx : |c x|≤U-1 := coded_bound hg h0 h1 hr _ hx
  have hcy : |c y|≤U-1 := coded_bound hg h0 h1 hr _ hy
  have hcz : |c z|≤U-1 := coded_bound hg h0 h1 hr _ hz
  have good : (Good (c y) r ∧ Good (c z) r) ∨
      (Good (c x) r ∧ (Good (c y) r ∨ Good (c z) r)) := by
    have g₁ := coded_good (r:=r) hg h0 h1 x (by linarith)
    have g₂ := coded_good (r:=r) hg h0 h1 y (by linarith)
    have g₃ := coded_good (r:=r) hg h0 h1 z (by linarith)
    dsimp only [c] at *
    tauto
  have HD (v : ℝ) : 0≤readD v ∧ readD v≤1/2 := by
    rw [readD_eq_norm]; exact gridDist_bound _
  change decode d (distanceProfile d) (c x) (c y) (c z) = r
  rw [decode_eq_on_strip hd (fun v hv => by
    show distanceProfile d v = distanceProfile readD v
    simp only [distanceProfile,hd v hv]) HD (by linarith : |c x|+1/2≤U)
    (by linarith : |c y|≤U) (by linarith : |c z|≤U)]
  exact decode_distance_two_good _ _ _ r hr0 (by linarith) good

end CW4.Upper
