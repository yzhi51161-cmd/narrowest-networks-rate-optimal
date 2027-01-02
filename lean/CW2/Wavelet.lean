import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! Dyadic lifting on a finite row, with signed-digit quantization. -/
noncomputable section

namespace CW2.Dyadic
set_option maxHeartbeats 2000000

def mid (v : ℕ → ℝ) (i : ℕ) : ℝ := v (i+1) - (v i + v (i+2)) / 2

def MidBound (m : ℕ) (v : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ i, i + 2 ≤ m → |mid v i| ≤ D

def cL (v : ℕ → ℝ) (k : ℕ) : ℝ := (3 * mid v (4*k) - mid v (4*k+2)) / 4

def cR (v : ℕ → ℝ) (k : ℕ) : ℝ := (mid v (4*k) - 3 * mid v (4*k+2)) / 4

def liftAt (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then 0 else (mid v (2*i-2) + mid v (2*i)) / 2

def coarsen (v : ℕ → ℝ) (i : ℕ) : ℝ := v (2*i) + liftAt v i

theorem lift_bound {m : ℕ} {D : ℝ} {v : ℕ → ℝ}
    (hD : 0 ≤ D) (h : MidBound (4*m) v D) {i : ℕ} (hi : i ≤ 2*m) :
    |liftAt v i| ≤ D := by
  unfold liftAt
  split_ifs with he
  · simpa
  · have h₁ := abs_le.mp (h (2*i-2) (by omega))
    have h₂ := abs_le.mp (h (2*i) (by omega))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem coeff_bound {m : ℕ} {D : ℝ} {v : ℕ → ℝ}
    (h : MidBound (4*m) v D) {k : ℕ} (hk : k < m) :
    |cL v k| ≤ D ∧ |cR v k| ≤ D := by
  have h₁ := abs_le.mp (h (4*k) (by omega))
  have h₂ := abs_le.mp (h (4*k+2) (by omega))
  unfold cL cR
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem decimate_mid (v : ℕ → ℝ) (i : ℕ) :
    mid (fun k => v (2*k)) i =
      mid v (2*i) + 2 * mid v (2*i+1) + mid v (2*i+2) := by
  simp [mid, Nat.mul_add, Nat.add_assoc]
  <;> ring

theorem coarsen_bound {m : ℕ} {D : ℝ} {v : ℕ → ℝ} (hD : 0 ≤ D)
    (h : MidBound (4*m) v D) : MidBound (2*m) (coarsen v) (8*D) := by
  intro i hi
  have a := abs_le.mp (h (2*i) (by omega))
  have b := abs_le.mp (h (2*i+1) (by omega))
  have c := abs_le.mp (h (2*i+2) (by omega))
  have e₀ := abs_le.mp (lift_bound hD h (i := i) (by omega))
  have e₁ := abs_le.mp (lift_bound hD h (i := i+1) (by omega))
  have e₂ := abs_le.mp (lift_bound hD h (i := i+2) hi)
  have id : mid (coarsen v) i =
      mid v (2*i) + 2*mid v (2*i+1) + mid v (2*i+2)
       + liftAt v (i+1) - (liftAt v i + liftAt v (i+2))/2 := by
    rw [← decimate_mid]
    simp [mid, coarsen]
    <;> ring
  rw [id]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def seg (v : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ := (1-t)*v i + t*v (i+1)

def atomL (j : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then t else if j = 1 then 1-2*t else if j = 2 then t-1 else 0

def atomR (j : ℕ) (t : ℝ) : ℝ :=
  if j = 1 then t else if j = 2 then 1-2*t else if j = 3 then t-1 else 0

theorem atom_bounds {j : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |atomL j t| ≤ 1 ∧ |atomR j t| ≤ 1 := by
  unfold atomL atomR
  split_ifs <;> constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem synth_cell (v : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    seg v i t = seg (coarsen v) (i/2) (((i%2 : ℕ) : ℝ) / 2 + t/2)
      + cL v (i/4)*atomL (i%4) t + cR v (i/4)*atomR (i%4) t := by
  let k := i/4
  have cases : i=4*k ∨ i=4*k+1 ∨ i=4*k+2 ∨ i=4*k+3 := by dsimp [k]; omega
  clear_value k
  have h₀ : coarsen v (2*k) = v (4*k) := by
    have h₁ : 2*k%2=0 := by omega
    have h₂ : 2*(2*k)=4*k := by omega
    simp [coarsen,liftAt,h₁,h₂]
  have h₁ : coarsen v (2*k+1) = v (4*k+2) + (mid v (4*k)+mid v (4*k+2))/2 := by
    have h₁ : (2*k+1)%2≠0 := by omega
    have h₂ : 2*(2*k+1)-2=4*k := by omega
    have h₃ : 2*(2*k+1)=4*k+2 := by omega
    simp [coarsen,liftAt,h₁,h₂,h₃]
  have h₂ : coarsen v (2*k+1+1) = v (4*k+4) := by
    have h₁ : (2*k+1+1)%2=0 := by omega
    have h₂ : 2*(2*k+1+1)=4*k+4 := by omega
    simp [coarsen,liftAt,h₁,h₂]
  rcases cases with hi|hi|hi|hi
  · subst i
    have hA : (4*k)/2 = 2*k := by omega
    have hB : (4*k)%2 = 0 := by omega
    have hC : (4*k)/4 = k := by omega
    have hD : (4*k)%4 = 0 := by omega
    rw [hA,hB,hC,hD]
    simp only [seg,h₀,h₁,h₂]
    norm_num [cL,cR,mid,atomL,atomR,Nat.add_assoc]
    <;> ring
  · subst i
    have hA : (4*k+1)/2 = 2*k := by omega
    have hB : (4*k+1)%2 = 1 := by omega
    have hC : (4*k+1)/4 = k := by omega
    have hD : (4*k+1)%4 = 1 := by omega
    rw [hA,hB,hC,hD]
    simp only [seg,h₀,h₁,h₂]
    norm_num [cL,cR,mid,atomL,atomR,Nat.add_assoc]
    <;> ring
  · subst i
    have hA : (4*k+2)/2 = 2*k+1 := by omega
    have hB : (4*k+2)%2 = 0 := by omega
    have hC : (4*k+2)/4 = k := by omega
    have hD : (4*k+2)%4 = 2 := by omega
    rw [hA,hB,hC,hD]
    simp only [seg,h₀,h₁,h₂]
    norm_num [cL,cR,mid,atomL,atomR,Nat.add_assoc]
    <;> ring
  · subst i
    have hA : (4*k+3)/2 = 2*k+1 := by omega
    have hB : (4*k+3)%2 = 1 := by omega
    have hC : (4*k+3)/4 = k := by omega
    have hD : (4*k+3)%4 = 3 := by omega
    rw [hA,hB,hC,hD]
    simp only [seg,h₀,h₁,h₂]
    norm_num [cL,cR,mid,atomL,atomR,Nat.add_assoc]
    <;> ring

def polarity (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

def residue (A c : ℝ) : ℕ → ℝ
  | 0 => c
  | k+1 => residue A c k - polarity (residue A c k) * (A/(2:ℝ)^(k+1))

def quant (A c : ℝ) (b : ℕ) : ℝ := c - residue A c b

theorem polarity_sign (x : ℝ) : polarity x = 1 ∨ polarity x = -1 := by
  unfold polarity; split_ifs <;> simp

theorem quant_expansion (A c : ℝ) (b : ℕ) :
    quant A c b = ∑ j ∈ Finset.range b, polarity (residue A c j) * (A/(2:ℝ)^(j+1)) := by
  induction b with
  | zero => simp [quant,residue]
  | succ b ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [quant,residue]
    <;> ring

theorem residue_bound {A c : ℝ} (hA : 0 ≤ A) (hc : |c| ≤ A) (b : ℕ) :
    |residue A c b| ≤ A/(2:ℝ)^b := by
  induction b with
  | zero => simpa [residue] using hc
  | succ b ih =>
    have h := abs_le.mp ih
    have hpow : 0 < (2:ℝ)^b := by positivity
    have hp : 0 ≤ A/(2:ℝ)^b := div_nonneg hA hpow.le
    rw [residue]
    simp only [pow_succ, div_mul_eq_div_div]
    unfold polarity
    split_ifs with he <;> simp only [one_mul, neg_one_mul] <;>
      apply abs_le.mpr <;> constructor <;> linarith

theorem quant_bound {A c : ℝ} (hA : 0 ≤ A) (hc : |c| ≤ A) (b : ℕ) :
    |quant A c b-c| ≤ A/(2:ℝ)^b := by
  simpa [quant] using residue_bound hA hc b

/- Even-index samples are untouched, while odd-index samples accumulate only
the previous lifting correction. No curvature claim is made about the lifted
values at odd-index centers. This is the sharper coefficient invariant. -/
def nbits (r : ℕ) := 2*r+4+(2*r)/3
def perturb (h : ℝ) (r : ℕ) : ℝ := (((4:ℝ)^r-1)/6)*h
def radius (h : ℝ) (r : ℕ) : ℝ := (4:ℝ)^r*h/2 + perturb h r

theorem perturb_nonneg {h : ℝ} (hh : 0≤h) (r : ℕ) : 0≤perturb h r := by
  apply mul_nonneg _ hh
  exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by norm_num)

theorem radius_nonneg {h : ℝ} (hh : 0≤h) (r : ℕ) : 0≤radius h r := by
  exact add_nonneg (by positivity) (perturb_nonneg hh r)

theorem perturb_step (h : ℝ) (r : ℕ) : perturb h (r+1) = radius h r := by
  simp only [perturb,radius,pow_succ]; ring

theorem radius_le {h : ℝ} (hh : 0≤h) (r : ℕ) :
    radius h r≤(2/3:ℝ)*(4:ℝ)^r*h := by
  unfold radius perturb; linarith

/-- Relative to the exact samples in the same mesh. -/
def Lifted (m : ℕ) (h : ℝ) (r : ℕ) (w v : ℕ→ℝ) : Prop :=
  (∀ i≤m, i%2=0 → v i=w i) ∧ ∀ i≤m, |v i-w i|≤perturb h r

theorem lifted_mid {h : ℝ} {r m : ℕ} {w v : ℕ→ℝ}
    (hs : MidBound m w ((4:ℝ)^r*h/2)) (hl : Lifted m h r w v)
    {i : ℕ} (hi : i+2≤m) (he : i%2=0) : |mid v i|≤radius h r := by
  have h0 := hl.1 i (by omega) he
  have h2 := hl.1 (i+2) hi (by omega)
  have ha := hs i hi
  have hb := hl.2 (i+1) (by omega)
  have hmid : mid v i = mid w i+(v (i+1)-w (i+1)) := by simp only [mid,h0,h2]; ring
  rw [hmid]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem lifted_coeff {h : ℝ} {r m : ℕ} {w v : ℕ→ℝ}
    (hs : MidBound (4*m) w ((4:ℝ)^r*h/2)) (hl : Lifted (4*m) h r w v)
    {k : ℕ} (hk : k<m) : |cL v k|≤radius h r ∧ |cR v k|≤radius h r := by
  have e₁ := abs_le.mp (lifted_mid hs hl (i:=4*k) (by omega) (by omega))
  have e₂ := abs_le.mp (lifted_mid hs hl (i:=4*k+2) (by omega) (by omega))
  unfold cL cR
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem lifted_coarsen {h : ℝ} (hh : 0≤h) {r m : ℕ} {w v : ℕ→ℝ}
    (hs : MidBound (4*m) w ((4:ℝ)^r*h/2)) (hl : Lifted (4*m) h r w v) :
    Lifted (2*m) h (r+1) (fun i => w (2*i)) (coarsen v) := by
  constructor
  · intro i hi he
    simp only [coarsen,liftAt,he,if_true,add_zero]
    exact hl.1 _ (by omega) (by omega)
  · intro i hi
    change |v (2*i)+liftAt v i-w (2*i)|≤_
    rw [hl.1 _ (by omega) (by omega),show w (2*i)+liftAt v i-w (2*i)=liftAt v i by ring,perturb_step]
    unfold liftAt
    split_ifs with he
    · simpa using radius_nonneg hh r
    · have e₁ := abs_le.mp (lifted_mid hs hl (i:=2*i-2) (by omega) (by omega))
      have e₂ := abs_le.mp (lifted_mid hs hl (i:=2*i) (by omega) (by omega))
      exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Exact, not lifted, data on all dyadic scales. -/
def TrueMid (h : ℝ) : ℕ → ℕ → (ℕ→ℝ) → Prop
  | 0,r,w => MidBound 4 w ((4:ℝ)^r*h/2)
  | R+1,r,w => MidBound (4*2^(R+1)) w ((4:ℝ)^r*h/2) ∧
      TrueMid h R (r+1) (fun i => w (2*i))

theorem bit_error_le {h : ℝ} (hh : 0≤h) (r : ℕ) :
    radius h r/(2:ℝ)^(nbits r) ≤ h/24/(2:ℝ)^((2*r)/3) := by
  apply (div_le_div_of_nonneg_right (radius_le hh r) (by positivity)).trans
  apply le_of_eq
  have e : (2:ℝ)^(2*r)=(4:ℝ)^r := by rw [pow_mul]; norm_num
  rw [nbits,pow_add,pow_add,e]
  norm_num
  field_simp <;> ring

def downT (i : ℕ) (t : ℝ) := ((i%2:ℕ):ℝ)/2+t/2
def cellWeight (i : ℕ) (t : ℝ) := |atomL (i%4) t|+|atomR (i%4) t|

theorem weight_nonneg (i : ℕ) (t : ℝ) : 0≤cellWeight i t :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem downT_range (i : ℕ) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    0≤downT i t ∧ downT i t≤1 := by
  have hi : ((i%2:ℕ):ℝ)≤1 := by exact_mod_cast (show i%2≤1 by omega)
  exact ⟨by unfold downT; positivity,by unfold downT; linarith⟩

theorem weight_le (i : ℕ) {t : ℝ} (ht : 0≤t) (ht' : t≤1) : cellWeight i t≤2 := by
  obtain ⟨hl,hr⟩ := atom_bounds (j:=i%4) ht ht'
  unfold cellWeight; linarith

/-- On a cell every detail weight is the absolute value of an affine
function. Thus a nonnegative combination is maximized at a cell endpoint. -/
theorem weight_convex (i : ℕ) (a b : ℝ) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    cellWeight i ((1-t)*a+t*b) ≤ (1-t)*cellWeight i a+t*cellWeight i b := by
  have hL : atomL (i%4) ((1-t)*a+t*b)=(1-t)*atomL (i%4) a+t*atomL (i%4) b := by
    unfold atomL; split_ifs <;> ring
  have hR : atomR (i%4) ((1-t)*a+t*b)=(1-t)*atomR (i%4) a+t*atomR (i%4) b := by
    unfold atomR; split_ifs <;> ring
  unfold cellWeight
  rw [hL,hR]
  have hl := abs_add_le ((1-t)*atomL (i%4) a) (t*atomL (i%4) b)
  have hr := abs_add_le ((1-t)*atomR (i%4) a) (t*atomR (i%4) b)
  simp only [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht] at hl hr
  linarith only [hl,hr,show
    (1-t)*(|atomL (i%4) a|+|atomR (i%4) a|)+t*(|atomL (i%4) b|+|atomR (i%4) b|)
      = (1-t)*|atomL (i%4) a|+t*|atomL (i%4) b|+((1-t)*|atomR (i%4) a|+t*|atomR (i%4) b|) by ring]

theorem downT_affine (i : ℕ) (a b t : ℝ) :
    downT i ((1-t)*a+t*b)=(1-t)*downT i a+t*downT i b := by unfold downT; ring

def comboWeight (u v w : ℝ) (i : ℕ) (t : ℝ) :=
  u*cellWeight i t+v*cellWeight (i/2) (downT i t)+
    w*cellWeight (i/2/2) (downT (i/2) (downT i t))

theorem comboWeight_convex {u v w : ℝ} (hu : 0≤u) (hv : 0≤v) (hw : 0≤w)
    (i : ℕ) (a b : ℝ) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    comboWeight u v w i ((1-t)*a+t*b) ≤ (1-t)*comboWeight u v w i a+t*comboWeight u v w i b := by
  unfold comboWeight
  rw [downT_affine i a b t,downT_affine (i/2) (downT i a) (downT i b) t]
  have h0 := mul_le_mul_of_nonneg_left (weight_convex i a b ht ht') hu
  have h1 := mul_le_mul_of_nonneg_left (weight_convex (i/2) (downT i a) (downT i b) ht ht') hv
  have h2 := mul_le_mul_of_nonneg_left
    (weight_convex (i/2/2) (downT (i/2) (downT i a)) (downT (i/2) (downT i b)) ht ht') hw
  exact (add_le_add (add_le_add h0 h1) h2).trans (le_of_eq (by ring))

theorem comboWeight_mod (u v w : ℝ) (i : ℕ) (t : ℝ) :
    comboWeight u v w i t=comboWeight u v w (i%16) t := by
  unfold comboWeight cellWeight downT
  have e0 : i%4=(i%16)%4 := by omega
  have e1 : i/2%4=(i%16)/2%4 := by omega
  have e2 : i/2/2%4=(i%16)/2/2%4 := by omega
  have e3 : i%2=(i%16)%2 := by omega
  have e4 : i/2%2=(i%16)/2%2 := by omega
  simp only [e0,e1,e2,e3,e4]

theorem comboWeight_bound {u v w C : ℝ} (hu : 0≤u) (hv : 0≤v) (hw : 0≤w)
    (hc : ∀ j<16, comboWeight u v w j 0≤C ∧ comboWeight u v w j 1≤C)
    (i : ℕ) {t : ℝ} (ht : 0≤t) (ht' : t≤1) : comboWeight u v w i t≤C := by
  have h := comboWeight_convex hu hv hw i 0 1 ht ht'
  have h0 : comboWeight u v w i 0≤C := by rw [comboWeight_mod]; exact (hc _ (by omega)).1
  have h1 : comboWeight u v w i 1≤C := by rw [comboWeight_mod]; exact (hc _ (by omega)).2
  calc
    _ ≤ (1-t)*comboWeight u v w i 0+t*comboWeight u v w i 1 := by simpa using h
    _ ≤ (1-t)*C+t*C := add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left h1 ht)
    _ = C := by ring

/-- Adjacent two levels cannot both attain their maximum. -/
theorem weight_pair (i : ℕ) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    cellWeight i t + cellWeight (i/2) (downT i t)≤3 := by
  have h := comboWeight_bound (u:=1) (v:=1) (w:=0) (C:=3) (by norm_num) (by norm_num)
    (by norm_num) (by
      intro j hj
      interval_cases j <;> norm_num [comboWeight,cellWeight,downT,atomL,atomR]) i ht ht'
  simpa [comboWeight] using h

/-- Three scaled levels: middle and fine weights cannot simultaneously peak. -/
theorem weight_triple (i : ℕ) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    cellWeight i t + cellWeight (i/2) (downT i t)+
      cellWeight (i/2/2) (downT (i/2) (downT i t))/2 ≤13/4 := by
  have h := comboWeight_bound (u:=1) (v:=1) (w:=1/2) (C:=13/4) (by norm_num) (by norm_num)
    (by norm_num) (by
      intro j hj
      interval_cases j <;> norm_num [comboWeight,cellWeight,downT,atomL,atomR]) i ht ht'
  simp only [comboWeight,one_mul] at h
  convert h using 1 <;> ring

/-- At the first triple the exact coefficient bounds are smaller. -/
theorem weight_first (i : ℕ) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    (1/32:ℝ)*cellWeight i t + (5/128)*cellWeight (i/2) (downT i t)+
      (21/1024)*cellWeight (i/2/2) (downT (i/2) (downT i t)) ≤229/2048 := by
  exact comboWeight_bound (u:=1/32) (v:=5/128) (w:=21/1024) (C:=229/2048)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro j hj
      interval_cases j <;> norm_num [comboWeight,cellWeight,downT,atomL,atomR]) i ht ht'

def qerr (h : ℝ) (r : ℕ) := radius h r/(2:ℝ)^(nbits r)

def shapeBudget (h : ℝ) : ℕ→ℕ→ℕ→ℝ→ℝ
  | 0,_,_,_ => 0
  | k+1,r,i,t => qerr h r*cellWeight i t+shapeBudget h k (r+1) (i/2) (downT i t)

theorem qerr_nonneg {h : ℝ} (hh : 0≤h) (r : ℕ) : 0≤qerr h r :=
  div_nonneg (radius_nonneg hh r) (by positivity)

theorem shapeBudget_nonneg {h : ℝ} (hh : 0≤h) (k r i : ℕ) (t : ℝ) :
    0≤shapeBudget h k r i t := by
  induction k generalizing r i t with
  | zero => simp [shapeBudget]
  | succ k ih => exact add_nonneg (mul_nonneg (qerr_nonneg hh _) (weight_nonneg _ _)) (ih _ _ _)

theorem shapeBudget_mono {h : ℝ} (hh : 0≤h) {k k' : ℕ} (hk : k≤k') (r i : ℕ) (t : ℝ) :
    shapeBudget h k r i t≤shapeBudget h k' r i t := by
  induction k generalizing k' r i t with
  | zero => exact shapeBudget_nonneg hh _ _ _ _
  | succ k ih =>
    cases k' with
    | zero => omega
    | succ k' => exact add_le_add_left (ih (by omega) _ _ _) _

theorem qerr_three {h : ℝ} (hh : 0≤h) (r : ℕ) (hr : r%3=0) :
    qerr h r≤h/24/(4:ℝ)^(r/3) ∧
      qerr h (r+1)≤h/24/(4:ℝ)^(r/3) ∧ qerr h (r+2)≤(h/24/(4:ℝ)^(r/3))/2 := by
  have e (s : ℕ) : (2:ℝ)^(2*s)=(4:ℝ)^s := by rw [pow_mul]; norm_num
  have h0 : (2*r)/3=2*(r/3) := by omega
  have h1 : (2*(r+1))/3=2*(r/3) := by omega
  have h2 : (2*(r+2))/3=2*(r/3)+1 := by omega
  refine ⟨?_,?_,?_⟩
  · simpa [qerr,h0,e] using bit_error_le hh r
  · simpa [qerr,h1,e] using bit_error_le hh (r+1)
  · simpa [qerr,h2,pow_succ,e,div_mul_eq_div_div] using bit_error_le hh (r+2)

theorem local_three {h : ℝ} (hh : 0≤h) (r i : ℕ) (hr : r%3=0) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    qerr h r*cellWeight i t + qerr h (r+1)*cellWeight (i/2) (downT i t)+
      qerr h (r+2)*cellWeight (i/2/2) (downT (i/2) (downT i t)) ≤
        (13/96:ℝ)*h/(4:ℝ)^(r/3) := by
  obtain ⟨h0,h1,h2⟩ := qerr_three hh r hr
  let q := h/24/(4:ℝ)^(r/3)
  have hq : 0≤q := by dsimp [q]; positivity
  have hm0 := mul_le_mul_of_nonneg_right h0 (weight_nonneg i t)
  have hm1 := mul_le_mul_of_nonneg_right h1 (weight_nonneg (i/2) (downT i t))
  have hm2 := mul_le_mul_of_nonneg_right h2 (weight_nonneg (i/2/2) (downT (i/2) (downT i t)))
  calc
    _ ≤ q*cellWeight i t+q*cellWeight (i/2) (downT i t)+q/2*cellWeight (i/2/2) (downT (i/2) (downT i t)) :=
      add_le_add (add_le_add hm0 hm1) hm2
    _ = q*(cellWeight i t+cellWeight (i/2) (downT i t)+cellWeight (i/2/2) (downT (i/2) (downT i t))/2) := by ring
    _ ≤ q*(13/4) := mul_le_mul_of_nonneg_left (weight_triple i ht ht') hq
    _ = _ := by dsimp [q]; ring

theorem grouped_tail {h : ℝ} (hh : 0≤h) (k r i : ℕ) (hr : r%3=0) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    shapeBudget h (3*k) r i t≤(13/72:ℝ)*h/(4:ℝ)^(r/3) := by
  induction k generalizing r i t with
  | zero => simp [shapeBudget]; positivity
  | succ k ih =>
    obtain ⟨ht1,ht1'⟩ := downT_range i ht ht'
    obtain ⟨ht2,ht2'⟩ := downT_range (i/2) ht1 ht1'
    obtain ⟨ht3,ht3'⟩ := downT_range (i/2/2) ht2 ht2'
    have ha := local_three hh r i hr ht ht'
    have hb := ih (r+1+1+1) (i/2/2/2) (by omega) ht3 ht3'
    have he : (r+1+1+1)/3=r/3+1 := by omega
    rw [he,pow_succ,div_mul_eq_div_div] at hb
    rw [show 3*(k+1)=3*k+1+1+1 by omega,shapeBudget,shapeBudget,shapeBudget]
    rw [show r+1+1=r+2 by omega]
    have hsum := add_le_add ha hb
    convert hsum using 1 <;> ring

theorem shapeBudget_bound {h : ℝ} (hh : 0≤h) (k i : ℕ) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    shapeBudget h k 0 i t≤(2893/18432:ℝ)*h := by
  let j := (k+2)/3
  by_cases hj : j=0
  · have hk : k=0 := by dsimp [j] at hj; omega
    subst k; simp [shapeBudget]; positivity
  let q := j-1
  have he : 3*j=3*q+1+1+1 := by dsimp [q]; omega
  have hh' : k≤3*j := by dsimp [j]; omega
  apply (shapeBudget_mono hh hh' 0 i t).trans
  rw [he,shapeBudget,shapeBudget,shapeBudget]
  obtain ⟨ht1,ht1'⟩ := downT_range i ht ht'
  obtain ⟨ht2,ht2'⟩ := downT_range (i/2) ht1 ht1'
  obtain ⟨ht3,ht3'⟩ := downT_range (i/2/2) ht2 ht2'
  have hb := grouped_tail hh q 3 (i/2/2/2) (by decide) ht3 ht3'
  have ha := mul_le_mul_of_nonneg_left (weight_first i ht ht') hh
  norm_num at hb
  norm_num [qerr,radius,perturb,nbits]
  nlinarith only [ha,hb]

/-- A coarsest CPWL spline plus a finite sum of signed bit-plane atoms. -/
def quantSpline (h : ℝ) : ℕ → ℕ → (ℕ → ℝ) → ℕ → ℝ → ℝ
  | 0, r, v, i, t =>
    seg (coarsen v) (i/2) (((i%2 : ℕ) : ℝ)/2+t/2)
      + quant (radius h r) (cL v (i/4)) (nbits r)*atomL (i%4) t
      + quant (radius h r) (cR v (i/4)) (nbits r)*atomR (i%4) t
  | R+1, r, v, i, t =>
    quantSpline h R (r+1) (coarsen v) (i/2) (((i%2 : ℕ) : ℝ)/2 + t/2)
      + quant (radius h r) (cL v (i/4)) (nbits r) * atomL (i%4) t
      + quant (radius h r) (cR v (i/4)) (nbits r) * atomR (i%4) t

/-- One scale's residual estimate, independent of the accumulated coarse spline. -/
theorem quant_cell_step {h : ℝ} (hh : 0≤h) (r m : ℕ) (w v : ℕ→ℝ)
    (hs : MidBound (4*m) w ((4:ℝ)^r*h/2)) (hl : Lifted (4*m) h r w v)
    (i : ℕ) (hi : i<4*m) (t z B : ℝ) (ht : 0≤t) (ht' : t≤1)
    (hco : |z-seg (coarsen v) (i/2) (downT i t)|≤B) :
    |z+quant (radius h r) (cL v (i/4)) (nbits r)*atomL (i%4) t+
      quant (radius h r) (cR v (i/4)) (nbits r)*atomR (i%4) t-seg v i t|
        ≤ B+qerr h r*cellWeight i t := by
  have hD : 0≤radius h r := radius_nonneg hh r
  have cb := lifted_coeff hs hl (k:=i/4) (by omega)
  have hleft := quant_bound hD cb.1 (nbits r)
  have hright := quant_bound hD cb.2 (nbits r)
  have l := abs_le.mp (calc
    |(quant (radius h r) (cL v (i/4)) (nbits r)-cL v (i/4))*atomL (i%4) t|
      = _ := abs_mul _ _
    _ ≤ qerr h r*|atomL (i%4) t| := mul_le_mul_of_nonneg_right hleft (abs_nonneg _))
  have w' := abs_le.mp (calc
    |(quant (radius h r) (cR v (i/4)) (nbits r)-cR v (i/4))*atomR (i%4) t|
      = _ := abs_mul _ _
    _ ≤ qerr h r*|atomR (i%4) t| := mul_le_mul_of_nonneg_right hright (abs_nonneg _))
  have hco' := abs_le.mp hco
  rw [synth_cell v i t]
  change |_ - (seg (coarsen v) (i/2) (downT i t)+_+_)|≤_
  unfold cellWeight
  rw [mul_add]
  exact abs_le.mpr ⟨by linarith only [l.1,l.2,w'.1,w'.2,hco'.1,hco'.2],
    by linarith only [l.1,l.2,w'.1,w'.2,hco'.1,hco'.2]⟩

theorem quantSpline_error {h : ℝ} (hh : 0≤h) (R r : ℕ) (w v : ℕ→ℝ)
    (hs : TrueMid h R r w) (hl : Lifted (4*2^R) h r w v)
    (i : ℕ) (hi : i<4*2^R) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    |quantSpline h R r v i t-seg v i t|≤shapeBudget h (R+1) r i t := by
  induction R generalizing r w v i t with
  | zero =>
    have h := quant_cell_step hh r 1 w v (by simpa [TrueMid] using hs) (by simpa using hl)
      i (by simpa using hi) t (seg (coarsen v) (i/2) (downT i t)) 0 ht ht' (by simp)
    simpa [quantSpline,downT,shapeBudget] using h
  | succ R ih =>
    let m := 2^(R+1)
    have hm : 2*m=4*2^R := by dsimp [m]; rw [pow_succ]; omega
    obtain ⟨hmids,hrest⟩ := hs
    have hnew := lifted_coarsen hh hmids hl
    rw [hm] at hnew
    have hn : i/2<4*2^R := by rw [pow_succ] at hi; omega
    have hmod : ((i%2:ℕ):ℝ)≤1 := by exact_mod_cast (show i%2≤1 by omega)
    have hco := ih (r+1) (fun i => w (2*i)) (coarsen v) hrest hnew (i/2) hn
      (((i%2:ℕ):ℝ)/2+t/2) (by positivity) (by linarith)
    have hstep := quant_cell_step hh r m w v hmids hl i hi t _ _ ht ht' hco
    simpa only [quantSpline,shapeBudget,downT,add_comm] using hstep

end CW2.Dyadic
