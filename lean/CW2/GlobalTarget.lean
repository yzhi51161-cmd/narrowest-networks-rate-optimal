import CW2.CoarseGrid2
import CW2.Layout
import CW2.PhysicalRows
import CW2.SplineHinges

noncomputable section
namespace CW2

theorem turnSign_eq_direction (i : ℕ) : turnSign i=Table.direction i := by
  induction i with
  | zero => norm_num [turnSign,Table.direction,Table.forward]
  | succ i ih =>
    rw [turnSign_succ,ih]
    unfold Table.direction Table.forward
    by_cases h : i%2=0
    · have h' : (i+1)%2≠0 := by omega
      simp [h,h']
    · have h' : (i+1)%2=0 := by omega
      simp [h,h']

def rowPhase (P : ℝ) (i : ℕ) (X : ℝ) := startP P i + turnSign i*(X-startX P i)

theorem rowPhase_eq (P : ℝ) (i : ℕ) (X : ℝ) :
    rowPhase P i X=Physical.phase P i (X-startX P i) := by
  rw [rowPhase,startP,turnSign_eq_direction]
  unfold Table.direction Physical.phase
  cases h : Table.forward i <;> simp [h] <;> ring

theorem rowPhase_range {P X : ℝ} (i : ℕ) (hx : startX P i≤X)
    (hx' : X≤startX P i+P) : 0≤rowPhase P i X ∧ rowPhase P i X≤P := by
  rw [rowPhase_eq]
  exact Physical.phase_range i (by linarith) (by linarith)

def coarseNodes (R : ℕ) (rows : ℕ→ℕ→ℝ) (i k : ℕ) : ℝ :=
  Dyadic.baseRow R (rows i) (Physical.phase (4*(2:ℝ)^R) i ((k:ℝ)*(2:ℝ)^(R+1)))

theorem coarse_row_piece (R i k : ℕ) (rows : ℕ→ℕ→ℝ) (hk : k<2)
    (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    Dyadic.baseRow R (rows i) (Physical.phase (4*(2:ℝ)^R) i (((k:ℝ)+t)*2^(R+1))) =
      (1-t)*coarseNodes R rows i k+t*coarseNodes R rows i (k+1) := by
  unfold coarseNodes Physical.phase
  have hpow : 4*(2:ℝ)^R=2*(2:ℝ)^(R+1) := by rw [pow_succ]; ring
  simp only [hpow]
  cases h : Table.forward i
  · simp only [h,Bool.false_eq_true,if_false]
    let j := 1-k
    have hj : j<2 := by dsimp [j]; omega
    have hj' : (j:ℝ)=1-(k:ℝ) := by dsimp [j]; rw [Nat.cast_sub (by omega)]; norm_num
    have h0 : 2*(2:ℝ)^(R+1)-((k:ℝ)+t)*2^(R+1)=((j:ℝ)+(1-t))*2^(R+1) := by rw [hj']; ring
    have h1 : 2*(2:ℝ)^(R+1)-(k:ℝ)*2^(R+1)=((j:ℝ)+1)*2^(R+1) := by rw [hj']; ring
    have h2 : 2*(2:ℝ)^(R+1)-((k+1:ℕ):ℝ)*2^(R+1)=(j:ℝ)*2^(R+1) := by rw [hj']; push_cast; ring
    rw [h0,h1,h2,Dyadic.baseRow_piece2 R j (rows i) hj (1-t) (by linarith) (by linarith)]
    ring
  · simp only [h,if_true]
    push_cast
    exact Dyadic.baseRow_piece2 R k (rows i) hk t ht ht'

theorem globalCoarse_row (R m i : ℕ) (rows : ℕ→ℕ→ℝ) (hi : i≤m)
    (X : ℝ) (hx : startX (4*2^R) i≤X) (hx' : X≤startX (4*2^R) i+4*2^R) :
    (globalCoarse2 ((2:ℝ)^(R+1)) (coarseNodes R rows) m).run X =
      Dyadic.baseRow R (rows i) (rowPhase (4*(2:ℝ)^R) i X) := by
  let a : ℝ := 2^(R+1)
  have ha : 0<a := by dsimp [a]; positivity
  have hP : 4*(2:ℝ)^R=2*a := by dsimp [a]; rw [pow_succ]; ring
  rw [hP] at hx hx' ⊢
  let u := (X-startX (2*a) i)/a
  have hu : 0≤u := div_nonneg (by linarith) ha.le
  have hu' : u≤(2:ℝ) := (div_le_iff₀ ha).2 (by linarith)
  obtain ⟨k,hk,hl,hhi⟩ := Physical.cover 2 (by decide) hu (by simpa using hu')
  let t := u-k
  have ht : 0≤t := by dsimp [t]; linarith
  have ht' : t≤1 := by dsimp [t]; linarith
  have he : X=(i:ℝ)*(2*a+1)+((k:ℝ)+t)*a := by
    dsimp [t,u,startX]
    field_simp [ha.ne']; ring
  have hphase : X-startX (2*a) i=((k:ℝ)+t)*a := by rw [he]; simp [startX]
  rw [rowPhase_eq]
  change (globalCoarse2 a (coarseNodes R rows) m).run X =
    Dyadic.baseRow R (rows i) (Physical.phase (2*a) i (X-startX (2*a) i))
  rw [hphase,he,globalCoarse2_core ha _ m i k hi hk t ht ht',←hP]
  exact (coarse_row_piece R i k rows hk t ht ht').symm

/-- Global continuous piecewise-linear extension of the signed detail on
one core. It is exactly zero on every other core and all joins. -/
def detailWord (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) (i : ℕ) :=
  let P : ℝ := 4*2^R
  SplineWord.pre (turnSign i) (startP P i-turnSign i*startX P i)
    (SplineWord.details h R 0 (rows i))

@[simp] theorem detailWord_run (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) (i : ℕ) (X : ℝ) :
    (detailWord h R rows i).run X =
      Dyadic.rowDetails h R 0 (rows i) (rowPhase (4*(2:ℝ)^R) i X) := by
  simp [detailWord,rowPhase]
  ring_nf

theorem detailWord_off (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) (i : ℕ) (X : ℝ)
    (hx : X≤startX (4*(2:ℝ)^R) i ∨ startX (4*(2:ℝ)^R) i+4*(2:ℝ)^R≤X) :
    (detailWord h R rows i).run X=0 := by
  rw [detailWord_run,rowPhase_eq]
  apply Dyadic.details_vanish
  unfold Physical.phase
  cases hp : Table.forward i <;> simp only [hp,Bool.false_eq_true,if_false,if_true] <;>
    rcases hx with hx|hx
  all_goals first | left; linarith | right; linarith

def allDetails (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) : ℕ→HingeSum
  | 0 => SplineWord.affine 0 0
  | i+1 => SplineWord.add (allDetails h R rows i) (detailWord h R rows i)
theorem allDetails_run (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) (n : ℕ) (X : ℝ) :
    (allDetails h R rows n).run X=∑ i∈Finset.range n,(detailWord h R rows i).run X := by
  induction n with
  | zero => simp [allDetails]
  | succ n ih => simp [allDetails,Finset.sum_range_succ,ih]

theorem startX_order {P : ℝ} (hP : 0≤P) {i j : ℕ} (hij : i<j) :
    startX P i+P≤startX P j := by
  unfold startX
  have h : (i:ℝ)+1≤j := by exact_mod_cast (show i+1≤j by omega)
  nlinarith [mul_le_mul_of_nonneg_right h (show 0≤P+1 by linarith)]

theorem allDetails_core (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) (n i : ℕ) (hi : i<n) (X : ℝ)
    (hx : startX (4*(2:ℝ)^R) i≤X) (hx' : X≤startX (4*(2:ℝ)^R) i+4*(2:ℝ)^R) :
    (allDetails h R rows n).run X =
      Dyadic.rowDetails h R 0 (rows i) (rowPhase (4*(2:ℝ)^R) i X) := by
  rw [allDetails_run,←detailWord_run h R rows i X]
  apply Finset.sum_eq_single i
  · intro j hj hne
    apply detailWord_off
    rcases lt_or_gt_of_ne hne with hji|hij
    · right; exact (startX_order (by positivity) hji).trans hx
    · left; exact hx'.trans (startX_order (by positivity) hij)
  · simp [hi]

theorem allDetails_gap (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) (n i : ℕ) (X : ℝ)
    (hx : startX (4*(2:ℝ)^R) i+4*(2:ℝ)^R≤X)
    (hx' : X≤startX (4*(2:ℝ)^R) (i+1)) :
    (allDetails h R rows n).run X=0 := by
  rw [allDetails_run]
  apply Finset.sum_eq_zero
  intro j hj
  apply detailWord_off
  by_cases hh : j ≤ i
  · right
    by_cases he : j=i
    · simpa [he] using hx
    · have hji : j < i := by omega
      have he := startX_order (by positivity : 0≤4*(2:ℝ)^R) hji
      linarith [show 0≤(2:ℝ)^R by positivity]
  · left
    by_cases he : j=i+1
    · simpa [he] using hx'
    · exact hx'.trans (by
        have hh' : i+1<j := by omega
        have he := startX_order (by positivity : 0≤4*(2:ℝ)^R) hh'
        linarith [show 0≤(2:ℝ)^R by positivity])

def targetSpline (h : ℝ) (R m : ℕ) (rows : ℕ→ℕ→ℝ) (D : ℝ) : HingeSum :=
  SplineWord.pre D 0
    (SplineWord.add (globalCoarse2 ((2:ℝ)^(R+1)) (coarseNodes R rows) m)
      (allDetails h R rows (m+1)))

theorem targetSpline_core (h : ℝ) (R m i : ℕ) (rows : ℕ→ℕ→ℝ) (D x : ℝ)
    (hi : i≤m) (hx : startX (4*(2:ℝ)^R) i≤D*x)
    (hx' : D*x≤startX (4*(2:ℝ)^R) i+4*(2:ℝ)^R) :
    (targetSpline h R m rows D).run x =
      Dyadic.rowSpline h R 0 (rows i) (rowPhase (4*(2:ℝ)^R) i (D*x)) := by
  simp only [targetSpline,SplineWord.pre_run,add_zero,SplineWord.add_run]
  rw [globalCoarse_row R m i rows hi _ hx hx',
    allDetails_core h R rows (m+1) i (by omega) _ hx hx',Dyadic.rowSplit]

theorem targetSpline_gap (h : ℝ) (R m i : ℕ) (rows : ℕ→ℕ→ℝ) (D x : ℝ)
    (hx : startX (4*(2:ℝ)^R) i+4*(2:ℝ)^R≤D*x)
    (hx' : D*x≤startX (4*(2:ℝ)^R) (i+1)) :
    (targetSpline h R m rows D).run x =
      (globalCoarse2 ((2:ℝ)^(R+1)) (coarseNodes R rows) m).run (D*x) := by
  simp [targetSpline,allDetails_gap h R rows (m+1) i (D*x) hx hx']

end CW2
