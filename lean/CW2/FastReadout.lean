import CW2.Shift
import CW2.Network

namespace CW2.FastReadout
open CW2.Readout

noncomputable section

/-- Inverse of the fixed leaky activation. -/
def invAct (α x : ℝ) : ℝ := min x (x/α)

theorem invAct_nonneg {α x : ℝ} (ha : 0  <  α) (hb : α  <  1) (hx : 0  ≤  x) :
    invAct α x = x := by
  apply min_eq_left
  rw [le_div_iff₀ ha]; nlinarith [mul_nonneg hx (sub_nonneg.mpr hb.le)]

theorem invAct_nonpos {α x : ℝ} (ha : 0  <  α) (hb : α  <  1) (hx : x  ≤  0) :
    invAct α x = x/α := by
  apply min_eq_right
  rw [div_le_iff₀ ha]; nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (sub_nonneg.mpr hb.le)]

theorem invAct_rho {α : ℝ} (ha : 0  <  α) (hb : α  <  1) (x : ℝ) :
    invAct α (rho α x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [rho_of_nonneg hb.le hx, invAct_nonneg ha hb hx]
  · rw [rho_of_nonpos hb.le hx, invAct_nonpos ha hb (mul_nonpos_of_nonneg_of_nonpos ha.le hx)]
    field_simp

theorem rho_invAct {α : ℝ} (ha : 0  <  α) (hb : α  <  1) (x : ℝ) :
    rho α (invAct α x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [invAct_nonneg ha hb hx,rho_of_nonneg hb.le hx]
  · rw [invAct_nonpos ha hb hx,rho_of_nonpos hb.le (div_nonpos_of_nonpos_of_nonneg hx ha.le)]
    field_simp

theorem invAct_increasing {α x y : ℝ} (ha : 0  <  α) (hb : α  <  1) (hxy : x  ≤  y) :
    y-x  ≤  invAct α y-invAct α x ∧ invAct α y-invAct α x  ≤  (y-x)/α := by
  by_cases hx : 0  ≤  x
  · rw [invAct_nonneg ha hb hx,invAct_nonneg ha hb (hx.trans hxy)]
    refine ⟨le_rfl,?_⟩
    rw [le_div_iff₀ ha]; nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hb.le)]
  by_cases hy : y  ≤  0
  · rw [invAct_nonpos ha hb hy,invAct_nonpos ha hb (hxy.trans hy)]
    rw [←sub_div]
    refine ⟨?_,le_rfl⟩
    rw [le_div_iff₀ ha]; nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hb.le)]
  rw [invAct_nonpos ha hb (le_of_not_ge hx),invAct_nonneg ha hb (le_of_not_ge hy)]
  constructor
  · have h : x/α  ≤  x := (div_le_iff₀ ha).mpr
      (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) (sub_nonneg.mpr hb.le)])
    linarith
  · have h : y  ≤  y/α := (le_div_iff₀ ha).mpr
      (by nlinarith [mul_nonneg (le_of_not_ge hy) (sub_nonneg.mpr hb.le)])
    rw [sub_div]; linarith

def jump (α r t v : ℝ) := (invAct α (r+t*v)-invAct α r)/t

theorem jump_secant {α t : ℝ} (ha : 0  <  α) (hb : α  <  1) (ht : 0  <  t) (r v : ℝ) :
    ∃ a : ℝ, 1  ≤  a ∧ a  ≤  1/α ∧ jump α r t v = a*v := by
  by_cases hv : v=0
  · subst v; exact ⟨1,le_rfl,(le_div_iff₀ ha).mpr (by linarith),by simp [jump]⟩
  let a := (invAct α (r+t*v)-invAct α r)/(t*v)
  refine ⟨a,?_,?_,?_⟩
  · rcases lt_or_gt_of_ne hv with hn | hp
    · have hh := (invAct_increasing ha hb (x:=r+t*v) (y:=r) (by nlinarith [mul_neg_of_pos_of_neg ht hn])).1
      dsimp [a]
      rw [le_div_iff_of_neg (mul_neg_of_pos_of_neg ht hn)]; linarith
    · have hh := (invAct_increasing ha hb (x:=r) (y:=r+t*v) (by nlinarith [mul_pos ht hp])).1
      dsimp [a]
      rw [le_div_iff₀ (mul_pos ht hp)]; linarith
  · rcases lt_or_gt_of_ne hv with hn | hp
    · have hh := (invAct_increasing ha hb (x:=r+t*v) (y:=r) (by nlinarith [mul_neg_of_pos_of_neg ht hn])).2
      dsimp [a]
      rw [div_le_iff_of_neg (mul_neg_of_pos_of_neg ht hn)]
      rw [show (1/α)*(t*v)=(t*v)/α by ring]
      rw [show r-(r+t*v)= -(t*v) by ring,neg_div] at hh
      linarith
    · have hh := (invAct_increasing ha hb (x:=r) (y:=r+t*v) (by nlinarith [mul_pos ht hp])).2
      dsimp [a]
      rw [div_le_iff₀ (mul_pos ht hp)]
      rw [show (1/α)*(t*v)=(t*v)/α by ring]
      rw [show r+t*v-r=t*v by ring] at hh
      exact hh
  · dsimp [a,jump]; field_simp [ht.ne',hv] <;> ring

/-- Two nearly opposite activations replace the volume-preserving lift.
The physical perturbation is θ(1−α); normalized backward gain is θξ. -/
def ξ (α : ℝ) := 2*α/(1+α)
def dα (α : ℝ) := (1-α)/(1+α)

def step (α θ : ℝ) (d : Digit) (z : Plane) : Plane :=
  let r := rho α z.1
  let s := rho α (-z.1+θ*(1-α)*z.2)
  (d.base*(1-(r+s)/(1-α)),(r-s)/(1+α))

def rawR (α : ℝ) (d : Digit) (z : Plane) :=
  ((1-α)*(1-z.1/d.base)+(1+α)*z.2)/2
def rawS (α : ℝ) (d : Digit) (z : Plane) :=
  ((1-α)*(1-z.1/d.base)-(1+α)*z.2)/2

def back (α θ : ℝ) (d : Digit) (z : Plane) : Plane :=
  (invAct α (rawR α d z),
   (invAct α (rawR α d z)+invAct α (rawS α d z))/(θ*(1-α)))

theorem rawR_step {α : ℝ} (ha : 0 < α) (hb : α < 1) (θ : ℝ) (d : Digit) (z : Plane) :
    rawR α d (step α θ d z) = rho α z.1 := by
  simp only [rawR,step]
  field_simp [(base_pos d).ne',show 1-α≠0 by linarith,show 1+α≠0 by linarith] <;> ring
theorem rawS_step {α : ℝ} (ha : 0 < α) (hb : α < 1) (θ : ℝ) (d : Digit) (z : Plane) :
    rawS α d (step α θ d z) = rho α (-z.1+θ*(1-α)*z.2) := by
  simp only [rawS,step]
  field_simp [(base_pos d).ne',show 1-α≠0 by linarith,show 1+α≠0 by linarith] <;> ring

theorem back_step {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (d : Digit) (z : Plane) :
    back α θ d (step α θ d z)=z := by
  simp only [back,rawR_step ha hb,rawS_step ha hb,invAct_rho ha hb]
  apply Prod.ext
  · rfl
  · dsimp; field_simp [hθ.ne',show 1-α≠0 by linarith] <;> ring

theorem step_back {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (d : Digit) (z : Plane) :
    step α θ d (back α θ d z)=z := by
  have h1 : (back α θ d z).1=invAct α (rawR α d z) := rfl
  have h2 : -(back α θ d z).1+θ*(1-α)*(back α θ d z).2=invAct α (rawS α d z) := by
    dsimp [back]; field_simp [hθ.ne',show 1-α≠0 by linarith] <;> ring
  rw [step,h2,h1]
  simp only [rho_invAct ha hb]
  apply Prod.ext <;> dsimp [rawR,rawS] <;>
    field_simp [(base_pos d).ne',show 1-α≠0 by linarith,show 1+α≠0 by linarith] <;> ring

def forward (α θ : ℝ) : List Digit → Plane → Plane
  | [],z => z
  | d::ds,z => forward α θ ds (step α θ d z)
def backward (α θ : ℝ) : List Digit → Plane → Plane
  | [],z => z
  | d::ds,z => back α θ d (backward α θ ds z)
theorem backward_forward {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (ds : List Digit) (z : Plane) :
    backward α θ ds (forward α θ ds z)=z := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih => simp only [backward,forward,ih,back_step ha hb hθ]
theorem forward_backward {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (ds : List Digit) (z : Plane) :
    forward α θ ds (backward α θ ds z)=z := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih => simp only [backward,forward,step_back ha hb hθ,ih]

theorem xi_pos {α : ℝ} (ha : 0 < α) : 0 < ξ α := by unfold ξ; positivity
theorem xi_le {α : ℝ} (ha : 0 < α) (hb : α < 1) : ξ α ≤ 1 := by
  unfold ξ; rw [div_le_one (by positivity)]; linarith
theorem dα_bound {α : ℝ} (ha : 0 < α) (hb : α < 1) : 0 ≤ dα α ∧ dα α ≤ 1 := by
  unfold dα; exact ⟨div_nonneg (sub_nonneg.mpr hb.le) (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩

/-- Exact normalized pullback of one incremental translation. -/
def pull (α θ u : ℝ) (d : Digit) (z b : Plane) : Plane :=
  let v := α*(b.2-dα α*b.1/d.base)
  let w := α*(-b.2-dα α*b.1/d.base)
  let a := jump α (rho α z.1) (u*θ) v
  let c := jump α (rho α (-z.1+θ*(1-α)*z.2)) (u*θ) w
  (θ*a,(a+c)/(1-α))

theorem pull_spec {α θ u : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (hu : 0 < u)
    (d : Digit) (z b : Plane) :
    delta z (pull α θ u d z b) u = back α θ d (delta (step α θ d z) b (u*θ*ξ α)) := by
  have hr : rawR α d (delta (step α θ d z) b (u*θ*ξ α)) =
      rho α z.1+(u*θ)*(α*(b.2-dα α*b.1/d.base)) := by
    calc
      _ = rawR α d (step α θ d z)+(u*θ)*(α*(b.2-dα α*b.1/d.base)) := by
        simp only [rawR,delta,ξ,dα]; field_simp [(base_pos d).ne',show 1+α≠0 by linarith] <;> ring
      _ = _ := by rw [rawR_step ha hb]
  have hs : rawS α d (delta (step α θ d z) b (u*θ*ξ α)) =
      rho α (-z.1+θ*(1-α)*z.2)+(u*θ)*(α*(-b.2-dα α*b.1/d.base)) := by
    calc
      _ = rawS α d (step α θ d z)+(u*θ)*(α*(-b.2-dα α*b.1/d.base)) := by
        simp only [rawS,delta,ξ,dα]; field_simp [(base_pos d).ne',show 1+α≠0 by linarith] <;> ring
      _ = _ := by rw [rawS_step ha hb]
  rw [back,hr,hs]
  simp only [delta,pull,jump,invAct_rho ha hb]
  apply Prod.ext <;> dsimp <;>
    field_simp [hθ.ne',hu.ne',show 1-α≠0 by linarith] <;> ring

/-- The essential global fold estimate: opposite secants differ by at most
1/α−1. In the wedge both inverse slopes can coincide, never causing growth. -/
theorem pull_bound {α θ u : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (hu : 0 < u)
    (d : Digit) (z b : Plane) :
    |(pull α θ u d z b).1|  ≤  θ*(|b.2|+|b.1|) ∧
    |(pull α θ u d z b).2|  ≤  |b.2|+|b.1| := by
  let v := α*(b.2-dα α*b.1/d.base)
  let w := α*(-b.2-dα α*b.1/d.base)
  obtain ⟨a,ha1,ha2,haJ⟩ := jump_secant ha hb (mul_pos hu hθ) (rho α z.1) v
  obtain ⟨c,hc1,hc2,hcJ⟩ := jump_secant ha hb (mul_pos hu hθ) (rho α (-z.1+θ*(1-α)*z.2)) w
  have hB := base_pos d
  have hd := dα_bound ha hb
  have ha0 : 0 ≤ a := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hαa : α*a ≤ 1 := by have h := (le_div_iff₀ ha).mp ha2; nlinarith
  have hαc : α*c ≤ 1 := by have h := (le_div_iff₀ ha).mp hc2; nlinarith
  have hS : |dα α*b.1/d.base| ≤ |b.1| := by
    rw [abs_div,abs_of_pos hB,abs_mul,abs_of_nonneg hd.1]
    apply (div_le_iff₀ hB).mpr
    have h1 := mul_le_mul_of_nonneg_right hd.2 (abs_nonneg b.1)
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ d.base by linarith [d.lower]) (abs_nonneg b.1)
    linarith
  change |θ*jump α (rho α z.1) (u*θ) v|  ≤  _ ∧
    |(jump α (rho α z.1) (u*θ) v+jump α (rho α (-z.1+θ*(1-α)*z.2)) (u*θ) w)/(1-α)|  ≤  _
  rw [haJ,hcJ]
  constructor
  · dsimp [v]
    rw [show θ*(a*(α*(b.2-dα α*b.1/d.base)))=θ*(α*a)*(b.2-dα α*b.1/d.base) by ring,
      abs_mul,abs_mul,abs_of_pos hθ,abs_of_nonneg (mul_nonneg ha.le ha0)]
    have hh := (abs_sub b.2 (dα α*b.1/d.base)).trans (add_le_add (le_refl _) hS)
    have hh' : (α*a)*|b.2-dα α*b.1/d.base| ≤ |b.2|+|b.1| := by
      simpa only [one_mul] using mul_le_mul hαa hh (abs_nonneg _) zero_le_one
    rw [mul_assoc θ (α*a) |b.2-dα α*b.1/d.base|]
    exact mul_le_mul_of_nonneg_left hh' hθ.le
  · have hcoef : |α*(a-c)/(1-α)| ≤ 1 := by
      rw [abs_div,abs_of_pos (show 0 < 1-α by linarith),div_le_one (by linarith)]
      apply abs_le.mpr
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left ha1 ha.le]
      · nlinarith [mul_le_mul_of_nonneg_left hc1 ha.le]
    have hcoef' : |α*(a+c)/((1+α)*d.base)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
      have hM : 2 ≤ (1+α)*d.base := by nlinarith [d.lower, mul_nonneg ha.le hB.le]
      linarith only [hαa,hαc,hM]
    rw [show (a*v+c*w)/(1-α) =
      (α*(a-c)/(1-α))*b.2-(α*(a+c)/((1+α)*d.base))*b.1 by
        dsimp [v,w,dα]; field_simp [(base_pos d).ne',show 1-α≠0 by linarith,show 1+α≠0 by linarith] <;> ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (abs_nonneg b.2))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef' (abs_nonneg b.1))

def disp (α θ lam : ℝ) : List Digit → ℝ → Plane → Plane
  | [],_,_ => (0,lam)
  | d::ds,u,z => pull α θ u d z (disp α θ lam ds (u*θ*ξ α) (step α θ d z))

def travel (α θ lam : ℝ) (ds : List Digit) (u : ℝ) := u*lam*(θ*ξ α)^ds.length

theorem disp_spec {α θ u : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (hu : 0 < u)
    (lam : ℝ) (ds : List Digit) (z : Plane) :
    forward α θ ds (delta z (disp α θ lam ds u z) u) =
      ((forward α θ ds z).1,(forward α θ ds z).2 + travel α θ lam ds u) := by
  induction ds generalizing u z with
  | nil => simp [forward,disp,delta,travel] <;> ring
  | cons d ds ih =>
    simp only [disp,forward,pull_spec ha hb hθ hu,step_back ha hb hθ]
    rw [ih (mul_pos (mul_pos hu hθ) (xi_pos ha))]
    simp only [travel,List.length_cons,pow_succ]
    congr 1
    ring

theorem disp_as_conjugate {α θ u : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (hu : 0 < u)
    (lam : ℝ) (ds : List Digit) (z : Plane) :
    delta z (disp α θ lam ds u z) u =
      backward α θ ds ((forward α θ ds z).1,(forward α θ ds z).2 + travel α θ lam ds u) := by
  rw [←disp_spec ha hb hθ hu lam ds z,backward_forward ha hb hθ]

theorem disp_bound {α θ u : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (hu : 0 < u)
    (lam : ℝ) (ds : List Digit) (z : Plane) :
    let A := (1+θ)^ds.length*|lam|
    |(disp α θ lam ds u z).1|  ≤  θ*A ∧ |(disp α θ lam ds u z).2|  ≤  A := by
  dsimp only
  induction ds generalizing u z with
  | nil => simp [disp,le_of_lt hθ,mul_nonneg]
  | cons d ds ih =>
    let b := disp α θ lam ds (u*θ*ξ α) (step α θ d z)
    let A := (1+θ)^ds.length*|lam|
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have ht : 0 < u*θ*ξ α := mul_pos (mul_pos hu hθ) (xi_pos ha)
    obtain ⟨h1,h2⟩ := ih ht (step α θ d z)
    change |b.1| ≤ θ*A at h1
    change |b.2| ≤ A at h2
    have hs : |b.2|+|b.1| ≤ (1+θ)*A := by linarith
    obtain ⟨hx,hy⟩ := pull_bound ha hb hθ hu d z b
    change |(pull α θ u d z b).1| ≤ _ ∧ |(pull α θ u d z b).2| ≤ _
    rw [show (1+θ)^(d::ds).length*|lam|=(1+θ)*A by simp only [List.length_cons,pow_succ,A]; ring]
    exact ⟨hx.trans (mul_le_mul_of_nonneg_left hs hθ.le),hy.trans hs⟩

theorem rho_lip {α : ℝ} (ha : 0 < α) (hb : α < 1) (x y : ℝ) :
    |rho α x-rho α y|  ≤  |x-y| := by
  have h (u v : ℝ) : rho α u  ≤  rho α v+|u-v| := by
    unfold rho
    apply max_le
    · linarith [le_max_left v (α*v),(abs_le.mp (le_refl |u-v|)).2]
    · have hα : α*(u-v)  ≤  |u-v| := by
        have h1 := mul_le_mul_of_nonneg_left (le_abs_self (u-v)) ha.le
        have h2 := mul_le_mul_of_nonneg_right hb.le (abs_nonneg (u-v))
        linarith only [h1,h2]
      linarith [hα,le_max_right v (α*v)]
  apply abs_le.mpr
  constructor
  · have h' := h y x
    rw [abs_sub_comm y x] at h'
    linarith
  · linarith [h x y]

theorem rho_abs_id {α : ℝ} (ha : 0 < α) (hb : α < 1) (x : ℝ) :
    rho α x+rho α (-x)=(1-α)*|x| ∧ rho α x-rho α (-x)=(1+α)*x := by
  rcases le_total 0 x with hx|hx
  · rw [rho_of_nonneg hb.le hx,rho_of_nonpos hb.le (neg_nonpos.mpr hx),abs_of_nonneg hx]
    constructor <;> ring
  · rw [rho_of_nonpos hb.le hx,rho_of_nonneg hb.le (neg_nonneg.mpr hx),abs_of_nonpos hx]
    constructor <;> ring

theorem step_close {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (d : Digit) (z : Plane) :
    |(step α θ d z).1-tent d z.1|  ≤  d.base*θ*|z.2| ∧
    |(step α θ d z).2-z.1|  ≤  θ*|z.2| := by
  obtain ⟨h1,h2⟩ := rho_abs_id ha hb z.1
  have h := rho_lip ha hb (-z.1+θ*(1-α)*z.2) (-z.1)
  rw [show -z.1+θ*(1-α)*z.2-(-z.1)=θ*(1-α)*z.2 by ring,
    abs_mul,abs_mul,abs_of_pos hθ,abs_of_pos (show 0 < 1-α by linarith)] at h
  constructor
  · change |d.base*(1-(rho α z.1+rho α (-z.1+θ*(1-α)*z.2))/(1-α))-tent d z.1|  ≤  _
    rw [show d.base*(1-(rho α z.1+rho α (-z.1+θ*(1-α)*z.2))/(1-α))-tent d z.1=
      -d.base*((rho α (-z.1+θ*(1-α)*z.2)-rho α (-z.1))/(1-α)) by
        unfold tent
        rw [show rho α z.1+rho α (-z.1+θ*(1-α)*z.2) =
          (1-α)*|z.1|+(rho α (-z.1+θ*(1-α)*z.2)-rho α (-z.1)) by linarith only [h1]]
        field_simp [show 1-α≠0 by linarith] <;> ring]
    rw [abs_mul,abs_neg,abs_of_pos (base_pos d),abs_div,abs_of_pos (show 0 < 1-α by linarith)]
    have hh : |rho α (-z.1+θ*(1-α)*z.2)-rho α (-z.1)|/(1-α) ≤ θ*|z.2| :=
      (div_le_iff₀ (by linarith : 0 < 1-α)).mpr (by nlinarith only [h])
    exact (mul_le_mul_of_nonneg_left hh (base_pos d).le).trans_eq (by ring)
  · change |(rho α z.1-rho α (-z.1+θ*(1-α)*z.2))/(1+α)-z.1| ≤ _
    rw [show (rho α z.1-rho α (-z.1+θ*(1-α)*z.2))/(1+α)-z.1=
        -(rho α (-z.1+θ*(1-α)*z.2)-rho α (-z.1))/(1+α) by
          field_simp [show 1+α≠0 by linarith]; linarith only [h2]]
    rw [abs_div,abs_neg,abs_of_pos (show 0 < 1+α by linarith),div_le_iff₀ (show 0 < 1+α by linarith)]
    nlinarith only [h,mul_nonneg ha.le (mul_nonneg hθ.le (abs_nonneg z.2))]

theorem jump_pos {α r t v : ℝ} (ha : 0 < α) (hb : α < 1)
    (ht : 0 < t) (h1 : 0 ≤ r) (h2 : 0 ≤ r+t*v) : jump α r t v=v := by
  rw [jump,invAct_nonneg ha hb h1,invAct_nonneg ha hb h2]
  field_simp [ht.ne'] <;> ring
theorem jump_neg {α r t v : ℝ} (ha : 0 < α) (hb : α < 1)
    (ht : 0 < t) (h1 : r ≤ 0) (h2 : r+t*v ≤ 0) : jump α r t v=v/α := by
  rw [jump,invAct_nonpos ha hb h1,invAct_nonpos ha hb h2]
  field_simp [ha.ne',ht.ne'] <;> ring

def slopeFactor (α q : ℝ) : ℝ := if q < 0 then 1 else α

/-- All four preactivation arguments have fixed signs on the strict cylinder.
The inverse has exactly the signed vertical gain on every regular branch. -/
theorem pull_on {α θ u q : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (hu : 0 < u)
    (d : Digit) (z b : Plane)
    (h : |z.1-q|+θ*(1-α)*|z.2|+u*θ*(|b.1|+|b.2|)  <  |q|)
    (hq : q≠0) :
    pull α θ u d z b =
      (θ*slopeFactor α q*(b.2-dα α*b.1/d.base),branch q*b.2-b.1/d.base) := by
  let v := b.2-dα α*b.1/d.base
  let w := -b.2-dα α*b.1/d.base
  have hd := dα_bound ha hb
  have hB := base_pos d
  have hS : |dα α*b.1/d.base| ≤ |b.1| := by
    rw [abs_div,abs_of_pos hB,abs_mul,abs_of_nonneg hd.1]
    apply (div_le_iff₀ hB).mpr
    have h1 := mul_le_mul_of_nonneg_right hd.2 (abs_nonneg b.1)
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ d.base by linarith [d.lower]) (abs_nonneg b.1)
    linarith
  have hv : |v| ≤ |b.1|+|b.2| := by
    dsimp [v]; exact (abs_sub _ _).trans (by linarith [hS])
  have hw : |w| ≤ |b.1|+|b.2| := by
    dsimp [w]
    exact (abs_sub _ _).trans (by rw [abs_neg]; linarith only [hS])
  have hD : |θ*(1-α)*z.2|=θ*(1-α)*|z.2| := by rw [abs_mul,abs_of_nonneg (mul_nonneg hθ.le (sub_nonneg.mpr hb.le))]
  have hDv : |(u*θ)*v| ≤ u*θ*(|b.1|+|b.2|) := by
    rw [abs_mul,abs_of_pos (mul_pos hu hθ)]
    exact mul_le_mul_of_nonneg_left hv (mul_nonneg hu.le hθ.le)
  have hDw : |(u*θ)*w| ≤ u*θ*(|b.1|+|b.2|) := by
    rw [abs_mul,abs_of_pos (mul_pos hu hθ)]
    exact mul_le_mul_of_nonneg_left hw (mul_nonneg hu.le hθ.le)
  have hz := abs_le.mp (le_refl |z.1-q|)
  have hp := abs_le.mp (le_refl |θ*(1-α)*z.2|)
  rw [hD] at hp
  have hjv := abs_le.mp hDv
  have hjw := abs_le.mp hDw
  have hnn : 0 ≤ θ*(1-α)*|z.2| := mul_nonneg (mul_nonneg hθ.le (sub_nonneg.mpr hb.le)) (abs_nonneg _)
  have hnn' : 0 ≤ u*θ*(|b.1|+|b.2|) := by positivity
  let z₂ := -z.1+θ*(1-α)*z.2
  change (θ*jump α (rho α z.1) (u*θ) (α*v),
    (jump α (rho α z.1) (u*θ) (α*v)+jump α (rho α z₂) (u*θ) (α*w))/(1-α)) = _
  rcases lt_or_gt_of_ne hq with hq|hq
  · rw [abs_of_neg hq] at h
    have hz0 : z.1 ≤ 0 := by linarith
    have hza : z.1+(u*θ)*v ≤ 0 := by linarith
    have hs0 : 0 ≤ z₂ := by dsimp [z₂]; linarith
    have hsb : 0 ≤ z₂+(u*θ)*α*w := by
      dsimp [z₂]
      have e : -(u*θ*(|b.1|+|b.2|))  ≤  (u*θ)*α*w := by
        have hm := mul_le_mul_of_nonneg_left hjw.1 ha.le
        nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hb.le) hnn']
      linarith only [hz.2,h, hp.1,e]
    rw [rho_of_nonpos hb.le hz0,rho_of_nonneg hb.le hs0,
      jump_neg ha hb (mul_pos hu hθ) (mul_nonpos_of_nonneg_of_nonpos ha.le hz0)
        (by convert mul_nonpos_of_nonneg_of_nonpos ha.le hza using 1 <;> ring),
      jump_pos ha hb (mul_pos hu hθ) hs0 (by convert hsb using 1 <;> ring),
      branch,if_pos hq,slopeFactor,if_pos hq]
    apply Prod.ext <;> dsimp [v,w,dα] <;>
      field_simp [ha.ne',show 1-α≠0 by linarith,show 1+α≠0 by linarith,(base_pos d).ne'] <;> ring
  · rw [abs_of_pos hq] at h
    have hz0 : 0 ≤ z.1 := by linarith
    have hza : 0 ≤ z.1+(u*θ)*(α*v) := by
      have e : -(u*θ*(|b.1|+|b.2|))  ≤  (u*θ)*(α*v) := by
        have hm := mul_le_mul_of_nonneg_left hjv.1 ha.le
        nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hb.le) hnn']
      linarith only [hz.1,h,hnn,e]
    have hs0 : z₂ ≤ 0 := by dsimp [z₂]; linarith
    have hsb : z₂+(u*θ)*w ≤ 0 := by dsimp [z₂]; linarith
    rw [rho_of_nonneg hb.le hz0,rho_of_nonpos hb.le hs0,
      jump_pos ha hb (mul_pos hu hθ) hz0 hza,
      jump_neg ha hb (mul_pos hu hθ) (mul_nonpos_of_nonneg_of_nonpos ha.le hs0)
        (by convert mul_nonpos_of_nonneg_of_nonpos ha.le hsb using 1 <;> ring),
      branch,if_neg (not_lt_of_ge hq.le),slopeFactor,if_neg (not_lt_of_ge hq.le)]
    apply Prod.ext <;> dsimp [v,w,dα] <;>
      field_simp [ha.ne',show 1-α≠0 by linarith,show 1+α≠0 by linarith,(base_pos d).ne'] <;> ring

def linearDisp (α lam : ℝ) : List Digit → ℝ → ℝ → Plane
  | [],_,_ => (0,lam)
  | d::ds,q,θ =>
    let v := linearDisp α lam ds (tent d q) θ
    (θ*slopeFactor α q*(v.2-dα α*v.1/d.base),branch q*v.2-v.1/d.base)

theorem linearDisp_zero (α lam : ℝ) (ds : List Digit) (q : ℝ) :
    linearDisp α lam ds q 0=(0,Readout.slope ds q*lam) := by
  induction ds generalizing q with
  | nil => simp [linearDisp,Readout.slope]
  | cons d ds ih => simp [linearDisp,Readout.slope,ih,mul_assoc]

theorem linearDisp_continuous (α lam : ℝ) (ds : List Digit) (q : ℝ) :
    Continuous (linearDisp α lam ds q) := by
  induction ds generalizing q with
  | nil => exact continuous_const
  | cons d ds ih =>
    have h := ih (tent d q)
    change Continuous (fun θ : ℝ =>
      (θ*slopeFactor α q*((linearDisp α lam ds (tent d q) θ).2-dα α*(linearDisp α lam ds (tent d q) θ).1/d.base),
        branch q*(linearDisp α lam ds (tent d q) θ).2-(linearDisp α lam ds (tent d q) θ).1/d.base))
    fun_prop

theorem local_disp {α : ℝ} (ha : 0 < α) (hb : α < 1) (lam : ℝ) (ds : List Digit)
    (q M : ℝ) (hM : 0 ≤ M) (hr : regular ds q) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {θ u : ℝ} (z : Plane),
      0 < θ → θ ≤ η → 0 < u → u ≤ 1 → |z.1-q| ≤ η → |z.2| ≤ M →
      disp α θ lam ds u z = linearDisp α lam ds q θ := by
  induction ds generalizing q M with
  | nil => exact ⟨1,zero_lt_one,le_rfl,by intros; rfl⟩
  | cons d ds ih =>
    obtain ⟨δ,hδ,hδ1,hchild⟩ := ih (tent d q) (|q|+M+1) (by positivity) hr.2
    let A : ℝ := (2:ℝ)^ds.length*|lam|
    have hA : 0 ≤ A := by dsimp [A]; positivity
    let η := min (min δ 1) (min (δ/(d.base*(1+M)+1)) (|q|/(2*(1+M+2*A))))
    have he : 0 < η := by
      dsimp [η]; have hq := abs_pos.mpr hr.1; have hb' := base_pos d; positivity
    have hδe : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have he1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have he2 : η ≤ δ/(d.base*(1+M)+1) := (min_le_right _ _).trans (min_le_left _ _)
    have he3 : η ≤ |q|/(2*(1+M+2*A)) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨η,he,he1,?_⟩
    intro θ u z hθ hθe hu hu1 hz1 hz2
    let t := u*θ*ξ α
    have hB := base_pos d
    have ht : 0 < t := mul_pos (mul_pos hu hθ) (xi_pos ha)
    have htθ : t ≤ θ := by dsimp [t]; nlinarith only [
      mul_le_mul_of_nonneg_right hu1 hθ.le,
      mul_le_mul_of_nonneg_left (xi_le ha hb) (mul_nonneg hu.le hθ.le)]
    have hθ1 := hθe.trans he1
    have hnext1 : |(step α θ d z).1-tent d q| ≤ δ := by
      calc
        _  ≤  |(step α θ d z).1-tent d z.1|+|tent d z.1-tent d q| := abs_sub_le _ _ _
        _  ≤  d.base*θ*|z.2| + d.base*|z.1-q| := add_le_add (step_close ha hb hθ d z).1 (tent_lip d z.1 q)
        _  ≤  d.base*η*M+d.base*η := by
          have h1 := mul_le_mul hθe hz2 (abs_nonneg _) he.le
          exact add_le_add (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1 hB.le)
            (mul_le_mul_of_nonneg_left hz1 hB.le)
        _  ≤  δ := by
          have h := (le_div_iff₀ (show 0 < d.base*(1+M)+1 by positivity)).mp he2
          nlinarith only [h,he]
    have hnext2 : |(step α θ d z).2| ≤ |q|+M+1 := by
      have h1 := abs_add_le ((step α θ d z).2-z.1) z.1
      have h2 := abs_add_le (z.1-q) q
      rw [sub_add_cancel] at h1 h2
      have hh := (step_close ha hb hθ d z).2
      have h3 := mul_le_mul hθ1 hz2 (abs_nonneg _) zero_le_one
      linarith only [h1,h2,hh,h3,hz1,he1]
    have hc := hchild (step α θ d z) hθ (hθe.trans hδe) ht (htθ.trans hθ1) hnext1 hnext2
    let v := disp α θ lam ds t (step α θ d z)
    have hbound : (1+θ)^ds.length*|lam| ≤ A := by
      dsimp [A]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith : 1+θ ≤ 2) _) (abs_nonneg _)
    have hv1 : |v.1| ≤ A := by
      have hh := (disp_bound ha hb hθ ht lam ds (step α θ d z)).1
      have hm := mul_le_mul_of_nonneg_left hbound hθ.le
      have hn := mul_le_mul_of_nonneg_right hθ1 hA
      linarith only [hh,hm,hn]
    have hv2 : |v.2| ≤ A := ((disp_bound ha hb hθ ht lam ds (step α θ d z)).2).trans hbound
    have hk : |z.1-q|+θ*(1-α)*|z.2|+u*θ*(|v.1|+|v.2|) < |q| := by
      have h0 : 0 ≤ 1-α := by linarith
      have h1 : θ*(1-α) ≤ η := by
        have h1' := mul_le_mul_of_nonneg_left (show 1-α ≤ 1 by linarith) hθ.le
        exact (show θ*(1-α) ≤ θ by simpa only [mul_one] using h1').trans hθe
      have hh := mul_le_mul h1 hz2 (abs_nonneg _) he.le
      have h2 : u*θ ≤ η := by
        have h2' := mul_le_mul_of_nonneg_right hu1 hθ.le
        exact (show u*θ ≤ θ by simpa only [one_mul] using h2').trans hθe
      have h3 := mul_le_mul h2 (add_le_add hv1 hv2) (add_nonneg (abs_nonneg _) (abs_nonneg _)) he.le
      have h4 := (le_div_iff₀ (show 0 < 2*(1+M+2*A) by positivity)).mp he3
      linarith only [hz1,hh,h3,h4,abs_pos.mpr hr.1]
    change pull α θ u d z v=_
    rw [pull_on ha hb hθ hu d z v hk hr.1]
    change (θ*slopeFactor α q*((disp α θ lam ds t (step α θ d z)).2-dα α*(disp α θ lam ds t (step α θ d z)).1/d.base),
      branch q*(disp α θ lam ds t (step α θ d z)).2-(disp α θ lam ds t (step α θ d z)).1/d.base)=_
    rw [hc]; rfl

end
end CW2.FastReadout
