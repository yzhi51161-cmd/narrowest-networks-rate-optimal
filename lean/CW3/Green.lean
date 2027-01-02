import CW3.Approx

namespace CW3.Approx
noncomputable section

/-- Readout of the first m second-difference controls, at normalized coordinate t. -/
def hingeReadout (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => a 0 + t*(a 1-a 0)
  | m+1, t => hingeReadout a m t +
      (a (m+2)-2*a (m+1)+a m)*max (t-(m+1:ℕ)) 0

/-- After the last knot, this readout simply extrapolates the last secant. -/
theorem hinge_tail (a : ℕ → ℝ) (m : ℕ) {t : ℝ} (ht : (m:ℝ) ≤ t) :
    hingeReadout a m t = a m + (t-m)*(a (m+1)-a m) := by
  induction m with
  | zero => simp [hingeReadout]
  | succ m ih =>
    have hmt : (m:ℝ) ≤ t := by push_cast at ht; linarith
    rw [hingeReadout, ih hmt, max_eq_left (sub_nonneg.mpr ht)]
    push_cast
    ring

/-- Future knots have exactly zero effect at points to the left of the next knot. -/
theorem hinge_freeze (a : ℕ → ℝ) (j m : ℕ) (hjm : j ≤ m) {t : ℝ}
    (ht : t ≤ (j:ℝ)+1) : hingeReadout a m t = hingeReadout a j t := by
  induction m, hjm using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    have hmt : t ≤ ((m+1:ℕ):ℝ) := by push_cast; exact ht.trans (by exact_mod_cast Nat.add_le_add_right hjm 1)
    rw [hingeReadout, max_eq_right (sub_nonpos.mpr hmt), mul_zero, add_zero, ih]

/-- On its jth cell the control readout equals the exact chord between adjacent samples. -/
theorem hinge_cell (a : ℕ → ℝ) (j m : ℕ) (hjm : j ≤ m) {t : ℝ}
    (hj : (j:ℝ) ≤ t) (ht : t ≤ (j:ℝ)+1) :
    hingeReadout a m t = lin (t-j) (a j) (a (j+1)) := by
  rw [hinge_freeze a j m hjm ht, hinge_tail a j hj, lin]
  ring

/-- The shared Dirichlet hat, vanishing at *both* endpoints. -/
def green (m r : ℕ) (u : ℝ) : ℝ :=
  min ((1-(r:ℝ)/m)*u) (((r:ℝ)/m)*(1-u))

def dd (a : ℕ → ℝ) (r : ℕ) : ℝ := a (r+2)-2*a (r+1)+a r

theorem hinge_sum (a : ℕ → ℝ) (s : ℕ) (t : ℝ) :
    hingeReadout a s t = a 0+t*(a 1-a 0) +
      ∑ r ∈ Finset.range s, dd a r*max (t-(r+1:ℕ)) 0 := by
  induction s with
  | zero => simp [hingeReadout]
  | succ s ih => rw [hingeReadout,ih,Finset.sum_range_succ]; unfold dd; ring

theorem green_id {m r : ℕ} (hm : 0 < m) (u : ℝ) :
    (m:ℝ)*green m r u = ((m:ℝ)-r)*u - max ((m:ℝ)*u-r) 0 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold green
  by_cases h : (m:ℝ)*u ≤ r
  · rw [max_eq_right (by linarith)]
    rw [min_eq_left (by field_simp; nlinarith)]
    field_simp ; ring
  · rw [max_eq_left (by linarith)]
    rw [min_eq_right (by field_simp; nlinarith)]
    field_simp; ring

theorem block_green (a : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    hingeReadout a (m-1) ((m:ℝ)*u) = lin u (a 0) (a m) -
       (m:ℝ)*∑ r ∈ Finset.range (m-1), dd a r * green m (r+1) u := by
  have htop : hingeReadout a (m-1) (m:ℝ)=a m := by
    rw [hinge_tail _ _ (by exact_mod_cast Nat.sub_le m 1)]
    rw [Nat.sub_add_cancel hm, Nat.cast_sub hm]
    push_cast
    ring
  have hsum := hinge_sum a (m-1) (m:ℝ)
  rw [htop] at hsum
  rw [hinge_sum,lin,hsum, Finset.mul_sum]
  have hg : ∀ r ∈ Finset.range (m-1),
    (m:ℝ)*(dd a r*green m (r+1) u) =
    u*(dd a r*max ((m:ℝ)-(r+1:ℕ)) 0) - dd a r*max ((m:ℝ)*u-(r+1:ℕ)) 0 := by
    intro r hr
    have hrm := Finset.mem_range.mp hr
    have hpos : (0:ℝ)≤(m:ℝ)-(r+1:ℕ) := by
      apply sub_nonneg.mpr; exact_mod_cast (show r+1 ≤ m by omega)
    rw [mul_left_comm, green_id hm, max_eq_left hpos]; ring
  rw [Finset.sum_congr rfl hg, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem natural_dd {f : ℝ → ℝ} {M start : ℕ} (r : ℕ) :
    dd (fun i => b f M (start+i)) r = step M * (curvature f M (start+r):ℝ) := by
  unfold dd b curvature
  push_cast
  rw [← Nat.add_assoc,← Nat.add_assoc]
  ring

/-- The exact coarse-chord-minus-hats identity for the *actual rounded nodes*. -/
theorem row_green (f : ℝ → ℝ) (M start : ℕ) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    hingeReadout (fun i => b f M (start+i)) (m-1) ((m:ℝ)*u) =
    lin u (b f M start) (b f M (start+m)) -
      ((m:ℝ)*step M) * ∑ r ∈ Finset.range (m-1),
       (curvature f M (start+r):ℝ)*green m (r+1) u := by
  rw [block_green _ hm]; simp only [Nat.add_zero]
  simp_rw [natural_dd, mul_assoc]
  rw [← Finset.mul_sum]

theorem cell_cover {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ r < m, (r:ℝ) ≤ (m:ℝ)*u ∧ (m:ℝ)*u ≤ r+1 := by
  let t := (m:ℝ)*u
  have ht0 : 0 ≤ t := mul_nonneg (by positivity) hu.1
  have ht1 : t ≤ m := by dsimp [t]; nlinarith [mul_nonneg (show (0:ℝ) ≤ m by positivity) (sub_nonneg.mpr hu.2)]
  let r := min ⌊t⌋₊ (m-1)
  refine ⟨r, by dsimp [r]; omega, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast (min_le_left ⌊t⌋₊ (m-1))) (Nat.floor_le ht0)
  · change t ≤ (min ⌊t⌋₊ (m-1):ℕ)+ (1:ℝ)
    rcases le_total ⌊t⌋₊ (m-1) with ha|hb
    · rw [min_eq_left ha]; exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right hb,Nat.cast_sub hm]
      norm_num; linarith

/-- Uniform approximation on a whole coarse row with no extra endpoint hypotheses. -/
theorem row_error {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {M start m : ℕ}
    (hM : 0 < M) (hm : 0 < m) (hs : start+m ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |hingeReadout (fun i => b f M (start+i)) (m-1) ((m:ℝ)*u) -
      lift f (((start:ℝ)+(m:ℝ)*u)*h M)| ≤ 3*eta M/8 := by
  obtain ⟨r,hr,hr₀,hr₁⟩ := cell_cover hm hu
  rw [hinge_cell _ r _ (by omega) hr₀ hr₁]
  have hp := cell_error hf hM (k:=start+r) (by omega)
    (u:=(m:ℝ)*u-r) (by constructor <;> linarith)
  have harg : lin ((m:ℝ)*u-r) (atGrid M (start+r)) (atGrid M (start+r+1)) =
    ((start:ℝ)+(m:ℝ)*u)*h M := by unfold lin atGrid; push_cast; ring
  rw [harg] at hp
  simpa only [Nat.add_assoc] using hp

end
end CW3.Approx

noncomputable section
namespace CW3.Approx

theorem b_span {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {M k l : ℕ} (hM : 0<M)
    (hkl : k ≤ l) (hl : l ≤ M) :
    (1-h M/2)*(((l:ℝ)-k)*h M) ≤ b f M l - b f M k := by
  rcases hkl.eq_or_lt with rfl|hlt
  · simp
  have hp := b_gap hf hM hlt.le hl
  have h' : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1≤l by omega)
  unfold atGrid eta at hp
  nlinarith [mul_nonneg (sq_nonneg (h M)) (show 0 ≤ (l:ℝ)-k-1 by linarith)]

theorem row_lower_from {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {M start m k : ℕ}
    (hM : 0 < M) (hm : 0 < m) (hs : start+m ≤ M) (hk : k ≤ start)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (1-h M/2)*(((start:ℝ)+(m:ℝ)*u-k)*h M) ≤
    hingeReadout (fun i => b f M (start+i)) (m-1) ((m:ℝ)*u) - b f M k := by
  obtain ⟨r,hr,hr₀,hr₁⟩ := cell_cover hm hu
  rw [hinge_cell _ r _ (by omega) hr₀ hr₁,lin]
  have ha := b_span hf hM (k:=k) (l:=start+r) (by omega) (by omega)
  have hb := b_span hf hM (k:=k) (l:=start+(r+1)) (by omega) (by omega)
  let t := (m:ℝ)*u-r
  have hw : 0 ≤ t := by dsimp [t]; linarith
  have hW : 0 ≤ 1-t := by dsimp [t]; linarith
  have hl := add_le_add (mul_le_mul_of_nonneg_left ha hW) (mul_le_mul_of_nonneg_left hb hw)
  dsimp only [t] at hl
  push_cast at hl
  linarith only [hl]

theorem row_upper_to {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {M start m k : ℕ}
    (hM : 0 < M) (hm : 0 < m) (hs : start+m ≤ k) (hk : k ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (1-h M/2)*(((k:ℝ)-((start:ℝ)+(m:ℝ)*u))*h M) ≤
    b f M k - hingeReadout (fun i => b f M (start+i)) (m-1) ((m:ℝ)*u) := by
  obtain ⟨r,hr,hr₀,hr₁⟩ := cell_cover hm hu
  rw [hinge_cell _ r _ (by omega) hr₀ hr₁,lin]
  have ha := b_span hf hM (k:=start+r) (l:=k) (by omega) hk
  have hb := b_span hf hM (k:=start+(r+1)) (l:=k) (by omega) hk
  let t := (m:ℝ)*u-r
  have hw : 0 ≤ t := by dsimp [t]; linarith
  have hW : 0 ≤ 1-t := by dsimp [t]; linarith
  have hl := add_le_add (mul_le_mul_of_nonneg_left ha hW) (mul_le_mul_of_nonneg_left hb hw)
  dsimp only [t] at hl
  push_cast at hl
  linarith only [hl]

end CW3.Approx

noncomputable section
namespace CW3.Approx

theorem green_reflect {m r : ℕ} (hm : 0 < m) (hr : r ≤ m) (u : ℝ) :
    green m (m-r) (1-u) = green m r u := by
  unfold green
  rw [Nat.cast_sub hr, min_comm]
  congr 1 <;> field_simp <;> ring

theorem green_sum_reflect {m : ℕ} (hm : 0 < m) (a : ℕ→ℝ) (u : ℝ) :
    ∑ r ∈ Finset.range (m-1), a ((m-1)-1-r) * green m (r+1) (1-u) =
    ∑ r ∈ Finset.range (m-1), a r * green m (r+1) u := by
  rw [← Finset.sum_range_reflect (fun r => a r * green m (r+1) u) (m-1)]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hr' := Finset.mem_range.mp hr
  have hri : (m-1)-1-r+1=m-(r+1) := by omega
  rw [hri, ← green_reflect hm (show r+1 ≤ m by omega) (1-u)]
  rw [sub_sub_cancel]

end CW3.Approx
