import CW2.HingeWord
import CW2.RowDetails

noncomputable section
namespace CW2
namespace SplineWord

def affine (c a : ℝ) : HingeSum := ⟨c,a,[]⟩
def add (u v : HingeSum) : HingeSum := ⟨u.constant+v.constant,u.slope+v.slope,u.knots++v.knots⟩
def scale (a : ℝ) (u : HingeSum) : HingeSum :=
  ⟨a*u.constant,a*u.slope,u.knots.map (fun z => (z.1,a*z.2))⟩

@[simp] theorem affine_run (c a x : ℝ) : (affine c a).run x = c+a*x := by
  simp [affine,HingeSum.run,hingeTerms]

private theorem terms_append (l k : List (ℝ × ℝ)) (x : ℝ) :
    hingeTerms (l++k) x = hingeTerms l x + hingeTerms k x := by
  induction l with
  | nil => simp [hingeTerms]
  | cons z l ih => rcases z with ⟨t,a⟩; simp [hingeTerms,ih,add_assoc]

private theorem terms_scale (a : ℝ) (l : List (ℝ × ℝ)) (x : ℝ) :
    hingeTerms (l.map (fun z => (z.1,a*z.2))) x = a*hingeTerms l x := by
  induction l with
  | nil => simp [hingeTerms]
  | cons z l ih => rcases z with ⟨t,k⟩; simp [hingeTerms,ih]; ring

@[simp] theorem add_run (u v : HingeSum) (x : ℝ) :
    (add u v).run x = u.run x+v.run x := by
  simp [add,HingeSum.run,terms_append]; ring
@[simp] theorem scale_run (a : ℝ) (u : HingeSum) (x : ℝ) :
    (scale a u).run x = a*u.run x := by
  simp [scale,HingeSum.run,terms_scale]; ring

/-- A hinge pulled back along either orientation of an affine coordinate. -/
def single (a b t k : ℝ) : HingeSum :=
  if a = 0 then affine (k*max (b-t) 0) 0
  else if 0 < a then ⟨0,0,[((t-b)/a,k*a)]⟩
  else ⟨k*(b-t),k*a,[((t-b)/a,-k*a)]⟩

@[simp] theorem single_run (a b t k x : ℝ) :
    (single a b t k).run x = k*max (a*x+b-t) 0 := by
  unfold single
  split_ifs with hz hp
  · simp [hz]
  all_goals
    have e : a*x+b-t = a*(x-(t-b)/a) := by field_simp; ring
    rw [e]
    simp only [HingeSum.run,hingeTerms,zero_mul,zero_add,add_zero]
    rcases le_total 0 (x-(t-b)/a) with h | h
    · rw [max_eq_left h]
      first
        | rw [max_eq_left (mul_nonneg hp.le h)]; ring
        | rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) h)]
          field_simp; ring
    · rw [max_eq_right h]
      first
        | rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hp.le h)]; ring
        | rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hp) h)]
          field_simp; ring

def termsIn (a b : ℝ) : List (ℝ × ℝ) → HingeSum
  | [] => affine 0 0
  | (t,k)::l => add (single a b t k) (termsIn a b l)

@[simp] theorem termsIn_run (a b x : ℝ) (l : List (ℝ × ℝ)) :
    (termsIn a b l).run x = hingeTerms l (a*x+b) := by
  induction l with
  | nil => simp [termsIn,hingeTerms]
  | cons z l ih => rcases z with ⟨t,k⟩; simp [termsIn,hingeTerms,ih]

def pre (a b : ℝ) (f : HingeSum) := add (affine (f.constant+f.slope*b) (f.slope*a))
  (termsIn a b f.knots)

@[simp] theorem pre_run (a b x : ℝ) (f : HingeSum) : (pre a b f).run x = f.run (a*x+b) := by
  simp only [pre,add_run,affine_run,termsIn_run]; unfold HingeSum.run; ring

def hatWord : HingeSum := ⟨0,0,[(-1,1),(0,-2),(1,1)]⟩
@[simp] theorem hatWord_run (x : ℝ) : hatWord.run x = Dyadic.hat x := by
  simp only [hatWord,HingeSum.run,hingeTerms,zero_add,zero_mul,one_mul,sub_zero,
    sub_neg_eq_add, add_zero]
  rcases le_or_gt x (-1) with h | h
  · rw [Dyadic.hat_neg h,max_eq_right (by linarith : x+1 ≤ 0),
      max_eq_right (by linarith : x ≤ 0),max_eq_right (by linarith : x-1 ≤ 0)]
    ring
  rcases le_or_gt x 0 with z | z
  · rw [Dyadic.hat_up h.le z,max_eq_left (by linarith : 0 ≤ x+1),max_eq_right z,
      max_eq_right (by linarith : x-1 ≤ 0)]
    ring
  rcases le_or_gt x 1 with h' | h'
  · rw [Dyadic.hat_down z.le h',max_eq_left (by linarith : 0 ≤ x+1),max_eq_left z.le,
      max_eq_right (by linarith : x-1 ≤ 0)]; ring
  · rw [Dyadic.hat_pos h'.le,max_eq_left (by linarith : 0 ≤ x+1),max_eq_left z.le,
      max_eq_left (by linarith : 0 ≤ x-1)]; ring

def psiWord (c : ℝ) := add (pre 1 (-c) hatWord) (scale (-1) (pre 1 (-(c+1)) hatWord))

@[simp] theorem psiWord_run (c z : ℝ) :
    (psiWord c).run z = Dyadic.hat (z-c) - Dyadic.hat (z-(c+1)) := by
  simp [psiWord,sub_eq_add_neg]

def beam (u w : ℕ → ℝ) (k : ℕ) := pre 1 (-(4*(k:ℝ)))
  (add (scale (u k) (psiWord 1)) (scale (w k) (psiWord 2)))

@[simp] theorem beam_run (u w : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    (beam u w k).run x = u k*Dyadic.psiL (x-4*k) + w k*Dyadic.psiR (x-4*k) := by
  simp [beam,Dyadic.psiL,Dyadic.psiR,sub_eq_add_neg]
  <;> norm_num

def beams (u w : ℕ → ℝ) : ℕ → HingeSum
  | 0 => affine 0 0
  | m+1 => add (beams u w m) (beam u w m)

@[simp] theorem beams_run (u w : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    (beams u w m).run x = Dyadic.planeSum m u w x := by
  induction m with
  | zero => simp [beams,Dyadic.planeSum]
  | succ m ih => simp [beams,Dyadic.planeSum,Finset.sum_range_succ,ih]

def coarse (v : ℕ → ℝ) : HingeSum :=
  ⟨v 0,v 1-v 0,[(1,Dyadic.dd v 0),(2,Dyadic.dd v 1),(3,Dyadic.dd v 2)]⟩
@[simp] theorem coarse_run (v : ℕ → ℝ) (x : ℝ) : (coarse v).run x = Dyadic.coarse4 v x := by
  simp [coarse,HingeSum.run,hingeTerms,Dyadic.coarse4,Dyadic.kink,max_comm,add_assoc]

def coarseTwo (v : ℕ→ℝ) : HingeSum := ⟨v 0,v 1-v 0,[(1,Dyadic.dd v 0)]⟩

@[simp] theorem coarseTwo_run (v : ℕ→ℝ) (x : ℝ) :
    (coarseTwo v).run x=Dyadic.coarse2 v x := by
  simp [coarseTwo,HingeSum.run,hingeTerms,Dyadic.coarse2,Dyadic.kink,max_comm]

def row (h : ℝ) : ℕ → ℕ → (ℕ → ℝ) → HingeSum
  | 0,r,v => add (pre (1/2) 0 (coarseTwo (Dyadic.coarsen v))) (beams
    (fun k => Dyadic.quant (Dyadic.radius h r) (Dyadic.cL v k) (Dyadic.nbits r))
    (fun k => Dyadic.quant (Dyadic.radius h r) (Dyadic.cR v k) (Dyadic.nbits r)) 1)
  | R+1,r,v => add (pre (1/2) 0 (row h R (r+1) (Dyadic.coarsen v))) (beams
    (fun k => Dyadic.quant (Dyadic.radius h r) (Dyadic.cL v k) (Dyadic.nbits r))
    (fun k => Dyadic.quant (Dyadic.radius h r) (Dyadic.cR v k) (Dyadic.nbits r)) (2^(R+1)))

@[simp] theorem row_run (h : ℝ) (R r : ℕ) (v : ℕ → ℝ) (x : ℝ) :
    (row h R r v).run x = Dyadic.rowSpline h R r v x := by
  induction R generalizing r v x with
  | zero => simp [row,Dyadic.rowSpline,div_eq_inv_mul]
  | succ R ih => simp [row,Dyadic.rowSpline,ih,div_eq_inv_mul]

def coarseRow : ℕ → (ℕ→ℝ) → HingeSum
  | 0,v => pre (1/2) 0 (coarseTwo (Dyadic.coarsen v))
  | R+1,v => pre (1/2) 0 (coarseRow R (Dyadic.coarsen v))

@[simp] theorem coarseRow_run (R : ℕ) (v : ℕ→ℝ) (x : ℝ) :
    (coarseRow R v).run x=Dyadic.baseRow R v x := by
  induction R generalizing v x with
  | zero => simp [coarseRow,Dyadic.baseRow,div_eq_inv_mul]
  | succ R ih => simp [coarseRow,Dyadic.baseRow,ih,div_eq_inv_mul]

def details (h : ℝ) (R r : ℕ) (v : ℕ→ℝ) := add (row h R r v) (scale (-1) (coarseRow R v))

@[simp] theorem details_run (h : ℝ) (R r : ℕ) (v : ℕ→ℝ) (x : ℝ) :
    (details h R r v).run x=Dyadic.rowDetails h R r v x := by
  simp [details,Dyadic.rowSplit]

end SplineWord
end CW2
