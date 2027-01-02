import Mathlib

/-! The three readout functions, expressed as translates of the same odd wave.
All identities include the knots. -/
noncomputable section
namespace CW4.Upper
open Set

def center (x : ℝ) := x-⌊x+1/2⌋
def rise (a b x : ℝ) := b*((1-a)*(2*x) - max (2*x-a) 0)
def raw (a b x : ℝ) := if 0 ≤ x then rise a b x else -rise a b (-x)
def wave (a b x : ℝ) := raw a b (center x)

theorem center_bounds (x : ℝ) : -(1/2:ℝ) ≤ center x ∧ center x < 1/2 := by
  unfold center
  constructor <;> linarith [Int.floor_le (x+1/2), Int.lt_floor_add_one (x+1/2)]

theorem center_shift (x : ℝ) (n : ℤ) : center (x+n) = center x := by
  unfold center
  rw [show x+(n:ℝ)+1/2=(x+1/2)+n by ring, Int.floor_add_intCast, Int.cast_add]
  ring

theorem wave_period (a b x : ℝ) (n : ℤ) : wave a b (x+n) = wave a b x := by
  rw [wave,wave,center_shift]

private theorem raw_odd {a : ℝ} (ha : 0<a) (b x : ℝ) : raw a b (-x) = -raw a b x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [raw,if_pos (by linarith),raw,if_neg (by linarith),neg_neg]
  · simp [raw,rise,max_eq_right (show -a≤0 by linarith)]
  · rw [raw,if_neg (by linarith),raw,if_pos hx.le,neg_neg]

private theorem raw_end {a : ℝ} (ha : 0<a) (ha' : a<1) (b : ℝ) :
    raw a b (1/2) = 0 := by
  rw [raw,if_pos (by norm_num),rise,max_eq_left (by linarith)]
  ring

theorem wave_on {a : ℝ} (ha : 0<a) (ha' : a<1) (b x : ℝ)
    (hl : -(1/2:ℝ) ≤ x) (hr : x ≤ 1/2) : wave a b x = raw a b x := by
  rcases lt_or_eq_of_le hr with hx | rfl
  · have hf : ⌊x+1/2⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith,by linarith⟩
    simp only [wave,center,hf,Int.cast_zero,sub_zero]
  · rw [wave,show center (1/2:ℝ) = -(1/2) by norm_num [center],raw_odd ha,raw_end ha ha']
    simp

theorem wave_odd {a : ℝ} (ha : 0<a) (ha' : a<1) (b x : ℝ) :
    wave a b (-x) = -wave a b x := by
  let z := center x
  let k := ⌊x+1/2⌋
  have hde : x = z+k := by dsimp [z,center,k]; ring
  have hb := center_bounds x
  calc
    wave a b (-x) = wave a b (-z + (-k : ℤ)) := by rw [Int.cast_neg]; congr 1; linarith
    _ = wave a b (-z) := wave_period _ _ _ _
    _ = raw a b (-z) := wave_on ha ha' _ _ (by dsimp [z]; linarith [hb.2]) (by dsimp [z]; linarith [hb.1])
    _ = -wave a b x := raw_odd ha _ _

theorem wave_seedFormula {a : ℝ} (ha : 0<a) (ha' : a<1) (b u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    wave a b (u/2) = b*((1-a)*max u 0 - max (u-a) 0 + a*max (u-1) 0) := by
  rw [wave_on ha ha' _ _ (by linarith [hu.1]) (by linarith [hu.2]),raw,if_pos (by linarith [hu.1]),rise,
    max_eq_left hu.1,max_eq_right (by linarith [hu.2] : u-1≤0),
    show 2*(u/2)=u by ring]
  ring

private def band (a b z : ℝ) :=
  if 2*z ≤ -a then b*a*(-1-2*z) else if 2*z ≤ a then b*(1-a)*(2*z) else b*a*(1-2*z)

private theorem raw_band {a : ℝ} (ha : 0<a) (b z : ℝ) : raw a b z = band a b z := by
  by_cases hz : 0≤z
  · rw [raw,if_pos hz,band,if_neg (by linarith),rise]
    split_ifs with h
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith)]; ring
  · rw [raw,if_neg hz,rise,band]
    split_ifs with h hh
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
    · linarith

private theorem wave_unroll {a : ℝ} (ha : 0<a) (ha' : a<1) (b x : ℝ)
    (hlo : -(3/2:ℝ) ≤ x) (hhi : x ≤ 1/2) :
    wave a b x = band a b (if x < -1/2 then x+1 else x) := by
  split_ifs with hx
  · have hper := wave_period a b x (1 : ℤ)
    rw [← hper]
    norm_num only [Int.cast_one]
    rw [wave_on ha ha' _ _ (by linarith) (by linarith),raw_band ha]
  · rw [wave_on ha ha' _ _ (by linarith) hhi,raw_band ha]

def readD (x : ℝ) := 1/4+wave (1/2) 1 (x-1/4)
def roundResid (ω x : ℝ) := wave (1-2*ω) (1/(4*ω)) x
def readPhi (x : ℝ) := 1/10+wave (2/5) (1/2) (x-1/5)+wave (1/10) (-2) (x-9/20)

theorem readD_int (x : ℝ) (k : ℤ) : readD (x+k) = readD x := by
  unfold readD; rw [show x+(k:ℝ)-1/4=(x-1/4)+k by ring,wave_period]

theorem readPhi_int (k : ℤ) (x : ℝ) : readPhi ((k:ℝ)+x) = readPhi x := by
  unfold readPhi
  rw [show (k:ℝ)+x-1/5=(x-1/5)+k by ring,show (k:ℝ)+x-9/20=(x-9/20)+k by ring,
    wave_period,wave_period]

theorem readD_center (x : ℝ) (hl : -(1/2:ℝ)≤x) (hr : x≤1/2) : readD x = |x| := by
  rw [readD,wave_unroll (by norm_num) (by norm_num) _ _ (by linarith) (by linarith)]
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h]; unfold band; split_ifs <;> linarith
  · rw [abs_of_nonneg h]; unfold band; split_ifs <;> linarith

private theorem circle_center (x : ℝ) : (center x : AddCircle (1:ℝ)) = (x : AddCircle (1:ℝ)) := by
  have hz : ((⌊x+1/2⌋ : ℝ) : AddCircle (1:ℝ)) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (1:ℝ)).2 ⟨⌊x+1/2⌋,by simp [zsmul_eq_mul]⟩
  rw [center,AddCircle.coe_sub,hz,sub_zero]

theorem readD_eq_norm (x : ℝ) : readD x = ‖(x : AddCircle (1:ℝ))‖ := by
  let k := ⌊x+1/2⌋
  have hx : x = center x + k := by dsimp [center,k]; ring
  have hb := center_bounds x
  calc
    readD x = readD (center x) := by nth_rw 1 [hx]; exact readD_int _ _
    _ = |center x| := readD_center _ hb.1 hb.2.le
    _ = ‖(x : AddCircle (1:ℝ))‖ := by
      rw [← circle_center x]
      symm; apply (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2
      rw [abs_one,abs_le]; exact ⟨hb.1,hb.2.le⟩

private theorem wave_tail {a : ℝ} (ha : 0<a) (ha' : a<1) (b x : ℝ)
    (hl : -1+a/2 ≤ x) (hr : x≤ -a/2) : wave a b x = b*a*(-1-2*x) := by
  rw [wave_unroll ha ha' b x (by linarith) (by linarith)]
  by_cases hx : x < -1/2
  · rw [if_pos hx,band,if_neg (by linarith)]
    by_cases hm : 2*(x+1)≤a
    · have he : 2*(x+1)=a := by linarith
      rw [if_pos hm,he]; linear_combination b*a*he
    · rw [if_neg hm]; ring
  · rw [if_neg hx,band,if_pos (by linarith)]

private theorem wave_middle {a : ℝ} (ha : 0<a) (ha' : a<1) (b x : ℝ)
    (hl : -a/2 ≤ x) (hr : x≤ a/2) : wave a b x = b*(1-a)*(2*x) := by
  rw [wave_on ha ha' b x (by linarith) (by linarith),raw]
  split_ifs <;> rw [rise,max_eq_right (by linarith)] <;> ring

theorem readPhi_neg (x : ℝ) (hl : -(1/2:ℝ) ≤ x) (hr : x ≤ 0) : readPhi x = 0 := by
  rw [readPhi,wave_tail (by norm_num) (by norm_num) _ _ (by linarith) (by linarith),
      wave_tail (by norm_num) (by norm_num) _ _ (by linarith) (by linarith)]
  ring

theorem readPhi_pos (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 2/5) : readPhi x = x := by
  rw [readPhi,wave_middle (by norm_num) (by norm_num) _ _ (by linarith) (by linarith),
      wave_tail (by norm_num) (by norm_num) _ _ (by linarith) (by linarith)]
  ring

private theorem norm_half (x : ℝ) : ‖((x-1/2:ℝ) : AddCircle (1:ℝ))‖ = 1/2 - |center x| := by
  rw [← readD_eq_norm]
  obtain ⟨hl,hr⟩ := center_bounds x
  by_cases hz : 0≤center x
  · have e : x-1/2 = (center x-1/2)+(⌊x+1/2⌋:ℝ) := by unfold center; ring
    rw [e,readD_int,readD_center _ (by linarith) (by linarith),abs_of_nonpos (by linarith),abs_of_nonneg hz]
    ring
  · have e : x-1/2 = (center x+1/2)+((⌊x+1/2⌋-1:ℤ):ℝ) := by push_cast; unfold center; ring
    rw [e,readD_int,readD_center _ (by linarith) (by linarith),abs_of_nonneg (by linarith),abs_of_nonpos (le_of_not_ge hz)]
    ring

theorem roundResid_eq_center {ω : ℝ} (h0 : 0<ω) (_h1 : ω<1/2) (x : ℝ)
    (h : ω ≤ ‖((x-1/2:ℝ) : AddCircle (1:ℝ))‖) : roundResid ω x = center x := by
  rw [norm_half] at h
  have hh : |center x|≤1/2-ω := by linarith
  obtain ⟨hl,hr⟩ := abs_le.mp hh
  unfold roundResid wave raw
  split_ifs <;> rw [rise,max_eq_right (by linarith)] <;> field_simp [h0.ne'] <;> ring

theorem roundResid_exact {ω : ℝ} (h0 : 0<ω) (h1 : ω<1/2) (x : ℝ)
    (h : ω ≤ ‖((x-1/2:ℝ) : AddCircle (1:ℝ))‖) : ∃ k : ℤ, x-roundResid ω x = k :=
  ⟨⌊x+1/2⌋,by rw [roundResid_eq_center h0 h1 x h,center]; ring⟩

private theorem raw_bound {a b : ℝ} (ha : 0<a) (ha' : a<1) (hb : 0≤b) (z : ℝ)
    (hl : -(1/2:ℝ)≤z) (hr : z≤1/2) : |raw a b z| ≤ b*a*(1-a) := by
  rw [raw_band ha,band]
  split_ifs with hneg hmid
  · rw [abs_mul,abs_of_nonneg (mul_nonneg hb ha.le),abs_of_nonpos (by linarith)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb ha.le); linarith
  · rw [abs_mul,abs_of_nonneg (mul_nonneg hb (by linarith)),mul_right_comm b a (1-a)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb (by linarith))
    exact abs_le.mpr ⟨by linarith,hmid⟩
  · rw [abs_mul,abs_of_nonneg (mul_nonneg hb ha.le),abs_of_nonneg (by linarith)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb ha.le); linarith

theorem roundResid_bound {ω : ℝ} (h0 : 0<ω) (h1 : ω<1/2) (x : ℝ) : |roundResid ω x| ≤ 1/2 := by
  obtain ⟨hl,hr⟩ := center_bounds x
  apply (raw_bound (a:=1-2*ω) (b:=1/(4*ω)) (by linarith) (by linarith) (by positivity) _ hl hr.le).trans
  field_simp [h0.ne']; nlinarith [sq_nonneg ω]

end CW4.Upper
