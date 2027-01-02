import CW2.RowSpline
noncomputable section
namespace CW2.Dyadic

def baseRow : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0,v,z => coarse2 (coarsen v) (z/2)
  | R+1,v,z => baseRow R (coarsen v) (z/2)

def bitPlanes (m r : ℕ) (h z : ℝ) (v : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (nbits r), (radius h r/(2:ℝ)^(j+1)) *
    planeSum m (fun k => polarity (residue (radius h r) (cL v k) j))
               (fun k => polarity (residue (radius h r) (cR v k) j)) z

def rowDetails (h : ℝ) : ℕ → ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0,r,v,z => bitPlanes 1 r h z v
  | R+1,r,v,z => rowDetails h R (r+1) (coarsen v) (z/2) + bitPlanes (2^(R+1)) r h z v

theorem rowSplit (h : ℝ) (R r : ℕ) (v : ℕ → ℝ) (z : ℝ) :
    rowSpline h R r v z = baseRow R v z + rowDetails h R r v z := by
  induction R generalizing r v z with
  | zero => simp [rowSpline,baseRow,rowDetails,bitPlanes,plane_bits]
  | succ R ih =>
    simp only [rowSpline,baseRow,rowDetails,ih,bitPlanes,plane_bits,add_assoc]

theorem planeSum_vanish (m : ℕ) (u w : ℕ → ℝ) {z : ℝ}
    (hz : z ≤ 0 ∨ 4*(m:ℝ) ≤ z) : planeSum m u w z = 0 := by
  unfold planeSum
  apply Finset.sum_eq_zero
  intro k hk
  have hk' : k<m := Finset.mem_range.mp hk
  have hc : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1≤m by omega)
  have h : z-4*k ≤ 0 ∨ 4 ≤ z-4*k := by
    rcases hz with h|h
    · left; linarith [Nat.cast_nonneg (α:=ℝ) k]
    · right; linarith
  rw [(psi_vanish h).1,(psi_vanish h).2]; ring

theorem details_vanish (h : ℝ) (R r : ℕ) (v : ℕ → ℝ) {z : ℝ}
    (hz : z ≤ 0 ∨ 4*(2:ℝ)^R ≤ z) : rowDetails h R r v z = 0 := by
  induction R generalizing r v z with
  | zero =>
    have hw : z≤0 ∨ 4*((1:ℕ):ℝ)≤z := by simpa using hz
    simp [rowDetails,bitPlanes,planeSum_vanish _ _ _ hw]
  | succ R ih =>
    have hc : z/2 ≤ 0 ∨ 4*(2:ℝ)^R ≤ z/2 := by
      rcases hz with h | h
      · left; linarith
      · right; rw [pow_succ] at h; linarith
    have hw : z ≤ 0 ∨ 4*((2^(R+1):ℕ):ℝ) ≤ z := by simpa using hz
    simp [rowDetails,ih _ _ hc,bitPlanes,planeSum_vanish _ _ _ hw]


theorem baseRow_left (R : ℕ) (v : ℕ → ℝ) : baseRow R v 0 = v 0 := by
  induction R generalizing v with
  | zero =>
    have h := coarse2_cell (coarsen v) 0 (by decide) (t:=0) (by norm_num) (by norm_num)
    simpa [baseRow,seg,coarsen,liftAt] using h
  | succ R ih => simp [baseRow,ih,coarsen,liftAt]

theorem baseRow_right (R : ℕ) (v : ℕ → ℝ) : baseRow R v (4*(2:ℝ)^R) = v (4*2^R) := by
  induction R generalizing v with
  | zero =>
    have h := coarse2_cell (coarsen v) 1 (by decide) (t:=1) (by norm_num) (by norm_num)
    norm_num [baseRow,seg,coarsen,liftAt] at h ⊢
    exact h
  | succ R ih =>
    have he : 4*(2:ℝ)^(R+1)/2 = 4*2^R := by rw [pow_succ]; ring
    have hn : (4*2^R)%2=0 := by omega
    have hd : 2*(4*2^R)=4*(2:ℕ)^(R+1) := by rw [pow_succ]; ring
    rw [baseRow,he,ih]
    simp [coarsen,liftAt,hn,hd]

theorem rowSpline_endpoints (h : ℝ) (R r : ℕ) (v : ℕ → ℝ) :
    rowSpline h R r v 0 = v 0 ∧ rowSpline h R r v (4*(2:ℝ)^R) = v (4*2^R) := by
  constructor
  · rw [rowSplit,baseRow_left,details_vanish _ _ _ _ (Or.inl le_rfl),add_zero]
  · rw [rowSplit,baseRow_right,details_vanish _ _ _ _ (Or.inr le_rfl),add_zero]

/-- Coarse row split into precisely two cells, each of width 2^(R+1). -/
theorem baseRow_piece2 (R k : ℕ) (v : ℕ→ℝ) (hk : k<2) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    baseRow R v (((k:ℝ)+t)*2^(R+1)) = (1-t)*baseRow R v ((k:ℝ)*2^(R+1)) +
      t*baseRow R v (((k:ℝ)+1)*2^(R+1)) := by
  induction R generalizing v with
  | zero =>
    have h0 := coarse2_cell (coarsen v) k hk (t:=0) (by norm_num) (by norm_num)
    have h1 := coarse2_cell (coarsen v) k hk (t:=1) (by norm_num) (by norm_num)
    have he (a:ℝ) : a*2/2=a := by ring
    simp only [baseRow,pow_zero,pow_one,he]
    simp [seg] at h0 h1
    simpa [coarse2_cell (coarsen v) k hk ht ht',h0,h1,seg]
  | succ R ih =>
    have q (a:ℝ) : a*2^(R+1+1)/2=a*2^(R+1) := by rw [pow_succ]; ring
    simp only [baseRow,q]
    exact ih (coarsen v)

end CW2.Dyadic
