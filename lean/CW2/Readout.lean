import Mathlib

namespace CW2.Readout

/-- A single signed digit and the base used after it. -/
structure Digit where
  bit : Bool
  base : ℝ
  lower : 8 ≤ base

noncomputable def sign (d : Digit) : ℝ := if d.bit then 1 else -1
noncomputable def tent (d : Digit) (u : ℝ) : ℝ := d.base * (1 - |u|)
noncomputable def pack : List Digit → ℝ → ℝ
  | [], u => u
  | d :: ds, u => sign d + pack ds u / d.base
noncomputable def run : List Digit → ℝ → ℝ
  | [], u => u
  | d :: ds, u => run ds (tent d u)
noncomputable def gain : List Digit → ℝ
  | [] => 1
  | d :: ds => d.base * gain ds

theorem base_pos (d : Digit) : 0 < d.base := by linarith [d.lower]
theorem gain_pos (ds : List Digit) : 0 < gain ds := by
  induction ds with
  | nil => norm_num [gain]
  | cons d ds ih => exact mul_pos (base_pos d) ih

theorem abs_sign (d : Digit) : |sign d| = 1 := by
  cases h : d.bit <;> norm_num [sign,h]

theorem pack_add (ds : List Digit) (u v : ℝ) :
    pack ds (u+v) = pack ds u + v / gain ds := by
  induction ds with
  | nil => simp [pack,gain]
  | cons d ds ih =>
    simp only [pack,gain,ih]
    field_simp [ne_of_gt (base_pos d), ne_of_gt (gain_pos ds)] <;> ring

theorem pack_append (as bs : List Digit) (u : ℝ) :
    pack (as ++ bs) u = pack as (pack bs u) := by
  induction as with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append,pack,ih]

theorem pack_bounded {M u : ℝ} (ds : List Digit) (hM : (8:ℝ)/7 ≤ M) (hu : |u| ≤ M) :
    |pack ds u| ≤ M := by
  induction ds with
  | nil => exact hu
  | cons d ds ih =>
    calc
      |pack (d::ds) u| ≤ |sign d| + |pack ds u / d.base| := abs_add_le _ _
      _ = 1 + |pack ds u| / d.base := by rw [abs_sign, abs_div, abs_of_pos (base_pos d)]
      _ ≤ M := by
        have h : |pack ds u| / d.base ≤ M - 1 :=
          (div_le_iff₀ (base_pos d)).2 (by nlinarith [d.lower, mul_nonneg (show 0 ≤ M-1 by linarith) (sub_nonneg.mpr d.lower)])
        linarith

theorem run_even (d : Digit) (ds : List Digit) (u : ℝ) :
    run (d::ds) (-u) = run (d::ds) u := by simp [run,tent]

theorem fold_pack (d : Digit) {u : ℝ} (hu : |u| ≤ 3) :
    tent d (sign d + u/d.base) = -sign d * u := by
  have hup : u / d.base ≤ 1 := (div_le_iff₀ (base_pos d)).2 (by linarith [(abs_le.mp hu).2, d.lower])
  have hlo : -1 ≤ u / d.base := (le_div_iff₀ (base_pos d)).2 (by linarith [(abs_le.mp hu).1, d.lower])
  cases h : d.bit
  · simp only [sign,h,Bool.false_eq_true,if_false,tent]
    rw [abs_of_nonpos (by linarith : -1 + u/d.base ≤ 0)]
    field_simp [ne_of_gt (base_pos d)] <;> ring
  · simp only [sign,h,if_true,tent]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 + u/d.base)]
    field_simp [ne_of_gt (base_pos d)] <;> ring

theorem run_signed (d : Digit) (ds : List Digit) (c : Digit) (u : ℝ) :
    run (d::ds) (-sign c*u) = run (d::ds) u := by
  cases h : c.bit <;> simp [sign,h,run,tent]

/-- Any prefix disappears before a nonempty decoder on the entire safe window. -/
theorem erase_prefix (pre : List Digit) (d : Digit) (ds : List Digit) {u : ℝ} (hu : |u| ≤ 3) :
    run (pre ++ d::ds) (pack pre u) = run (d::ds) u := by
  induction pre with
  | nil => rfl
  | cons c cs ih =>
    change run (cs ++ d::ds) (tent c (sign c+pack cs u/c.base)) = _
    rw [fold_pack c (pack_bounded cs (by norm_num : (8:ℝ)/7 ≤ 3) hu)]
    have hnon : cs ++ d::ds ≠ [] := by simp
    obtain ⟨a,as,ha⟩ := List.exists_cons_of_ne_nil hnon
    rw [ha,run_signed,← ha]
    exact ih

theorem run_left (ds : List Digit) {u v : ℝ} (hu : u ≤ -2) (hv : v ≤ -2) :
    run ds v - run ds u = gain ds*(v-u) := by
  induction ds generalizing u v with
  | nil => simp [run,gain]
  | cons d ds ih =>
    have hstep (a : ℝ) (ha : a ≤ -2) : tent d a = d.base*(1+a) := by
      rw [tent,abs_of_nonpos (by linarith)]
      ring
    simp only [run,gain,hstep u hu,hstep v hv]
    rw [ih (by nlinarith [mul_nonneg (le_of_lt (base_pos d)) (show 0 ≤ -2-u by linarith),d.lower])
           (by nlinarith [mul_nonneg (le_of_lt (base_pos d)) (show 0 ≤ -2-v by linarith),d.lower])]
    ring

theorem run_right (e : Digit) (ds : List Digit) {u v : ℝ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    run (e::ds) v - run (e::ds) u = -gain (e::ds)*(v-u) := by
  simp only [run,gain,tent,abs_of_pos (show 0 < u by linarith),abs_of_pos (show 0 < v by linarith)]
  rw [run_left ds
    (by nlinarith [mul_nonneg (le_of_lt (base_pos e)) (show 0 ≤ u-2 by linarith),e.lower])
    (by nlinarith [mul_nonneg (le_of_lt (base_pos e)) (show 0 ≤ v-2 by linarith),e.lower])]
  ring

private theorem digit_range (d : Digit) {z t : ℝ} (hz : |z| ≤ (3:ℝ)/2) (ht : |t| ≤ (1:ℝ)/16) :
    |z / d.base + t| ≤ (1:ℝ)/4 := by
  have hq : |z| / d.base ≤ (3:ℝ)/16 := (div_le_iff₀ (base_pos d)).2 (by linarith [d.lower])
  calc
    |z/d.base+t| ≤ |z/d.base|+|t| := abs_add_le _ _
    _ ≤ (1:ℝ)/4 := by rw [abs_div,abs_of_pos (base_pos d)]; linarith

private theorem read_core (d e : Digit) (ds : List Digit) {z t : ℝ}
    (hz : |z| ≤ (3:ℝ)/2) (ht : |t| ≤ (1:ℝ)/16) :
    run (d::e::ds) (sign d + z/d.base + (3/2+t)) -
      run (d::e::ds) (sign d + z/d.base + 3/2) = -sign d*gain (d::e::ds)*t := by
  have h1 := abs_le.mp (digit_range d hz ht)
  have h0 := abs_le.mp (digit_range d hz (by norm_num : |(0:ℝ)| ≤ 1/16))
  simp only [add_zero] at h0
  cases h : d.bit
  · simp only [sign,h,Bool.false_eq_true,if_false]
    change run (e::ds) (tent d _) - run (e::ds) (tent d _) = _
    rw [tent,tent,abs_of_nonneg (by linarith : 0 ≤ -1+z/d.base+(3/2+t)),
        abs_of_nonneg (by linarith : 0 ≤ -1+z/d.base+3/2)]
    rw [run_right e ds (by nlinarith [d.lower,mul_nonneg (le_of_lt (base_pos d)) (show 0 ≤ 1/4-z/d.base by linarith)])
                       (by nlinarith [d.lower,mul_nonneg (le_of_lt (base_pos d)) (show 0 ≤ 1/4-(z/d.base+t) by linarith)])]
    simp only [gain]; ring
  · simp only [sign,h,if_true]
    change run (e::ds) (tent d _) - run (e::ds) (tent d _) = _
    rw [tent,tent,abs_of_nonneg (by linarith : 0 ≤ 1+z/d.base+(3/2+t)),
        abs_of_nonneg (by linarith : 0 ≤ 1+z/d.base+3/2)]
    rw [run_left (e::ds) (by nlinarith [d.lower,mul_nonneg (le_of_lt (base_pos d)) (show 0 ≤ z/d.base+1/4 by linarith)])
                         (by nlinarith [d.lower,mul_nonneg (le_of_lt (base_pos d)) (show 0 ≤ z/d.base+t+1/4 by linarith)])]
    simp only [gain]; ring

/-- Uniform affine readout cylinder for any prefix and arbitrary unused bounded tail. -/
theorem read_digit (pre : List Digit) (d e : Digit) (ds : List Digit) {z t : ℝ}
    (hz : |z| ≤ (3:ℝ)/2) (ht : |t| ≤ (1:ℝ)/16) :
    let C := pack pre (sign d + z/d.base)
    run (pre ++ d::e::ds) (C+(3/2+t)/gain pre) -
      run (pre ++ d::e::ds) (C+(3/2)/gain pre) = -sign d*gain (d::e::ds)*t := by
  dsimp only
  rw [←pack_add, ←pack_add]
  have h1 := abs_le.mp (digit_range d hz ht)
  have h0 := abs_le.mp (digit_range d hz (by norm_num : |(0:ℝ)| ≤ 1/16))
  simp only [add_zero] at h0
  have hb := abs_le.mp (le_of_eq (abs_sign d))
  rw [erase_prefix pre d (e::ds) (abs_le.mpr ⟨by linarith, by linarith⟩),
      erase_prefix pre d (e::ds) (abs_le.mpr ⟨by linarith, by linarith⟩)]
  exact read_core d e ds hz ht

noncomputable def reserve : List Digit → ℝ
  | [] => 2
  | d::ds => 1 + reserve ds / d.base

theorem reserve_pos (ds : List Digit) : 0 < reserve ds := by
  induction ds with
  | nil => norm_num [reserve]
  | cons d ds ih => simp only [reserve]; have hb := base_pos d; positivity

/-- Outside the finite rightmost surviving cylinder all subsequent tents are affine. -/
theorem exit_right (as : List Digit) (e : Digit) (ds : List Digit) {u v : ℝ}
    (hu : reserve as ≤ u) (hv : reserve as ≤ v) :
    run (as++e::ds) v - run (as++e::ds) u = -gain (as++e::ds)*(v-u) := by
  induction as generalizing u v with
  | nil => exact run_right e ds hu hv
  | cons a as ih =>
    have hre (x : ℝ) (hx : reserve (a::as) ≤ x) : reserve as ≤ -tent a x := by
      have hx0 : 0 < x := lt_of_lt_of_le (reserve_pos (a::as)) hx
      have hg : reserve as / a.base ≤ x - 1 := by simp only [reserve] at hx; linarith
      have hh := (div_le_iff₀ (base_pos a)).mp hg
      rw [tent,abs_of_pos hx0]
      linarith
    have hnon : as ++ e::ds ≠ [] := by simp
    obtain ⟨b,bs,hb⟩ := List.exists_cons_of_ne_nil hnon
    have he (x : ℝ) : run (as++e::ds) (tent a x) = run (as++e::ds) (-tent a x) := by
      rw [hb,run_even]
    change run (as++e::ds) (tent a v) - run (as++e::ds) (tent a u) = _
    rw [he v,he u,ih (hre u hu) (hre v hv)]
    simp only [List.cons_append,gain,tent,abs_of_pos (lt_of_lt_of_le (reserve_pos _) hu),
      abs_of_pos (lt_of_lt_of_le (reserve_pos _) hv)]
    ring

/-- Exact V-shape throughout the guarded gap between consecutive row addresses. -/
theorem gap (pre : List Digit) (d : Digit) (as : List Digit) (e : Digit) (ds : List Digit)
    {u v : ℝ} (hu : |u| ≤ 1 - reserve as / d.base) (hv : |v| ≤ 1 - reserve as / d.base) :
    let decoder := pre ++ d :: (as++e::ds)
    run decoder (pack pre v) - run decoder (pack pre u)
        = gain (d::(as++e::ds))*(|v|-|u|) := by
  dsimp only
  have hp := div_pos (reserve_pos as) (base_pos d)
  rw [erase_prefix pre d _ (show |v| ≤ 3 by linarith),
      erase_prefix pre d _ (show |u| ≤ 3 by linarith)]
  change run (as++e::ds) (tent d v) - run (as++e::ds) (tent d u) = _
  have hh (x : ℝ) (hx : |x| ≤ 1-reserve as/d.base) : reserve as ≤ tent d x := by
    have hs : reserve as/d.base ≤ 1-|x| := by linarith
    have hr := (div_le_iff₀ (base_pos d)).mp hs
    unfold tent; linarith
  rw [exit_right as e ds (hh u hu) (hh v hv)]
  simp only [tent,gain]; ring

end CW2.Readout
