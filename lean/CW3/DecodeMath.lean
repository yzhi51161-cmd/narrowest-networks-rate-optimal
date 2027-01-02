import CW4.FoldUniform

noncomputable section
namespace CW3.DM
open Set

structure BitOp where
  v : ℝ
  κ : ℝ

def hat (v p : ℝ) := min ((1-v)*p) (v*(1-p))
def gate (v p C z : ℝ) := min (hat v p) (C*max (z-1/2) 0)
def step (d : ℕ) (c p : ℝ) (op : BitOp) (z : ℝ) :=
  CW4.tent z + (1/(6*2^d))*op.κ*c*gate op.v p (16*2^d) z

def scan (c p : ℝ) : List BitOp → ℝ → ℝ
  | [], z => z
  | op::ops, z => scan c p ops (step ops.length c p op z)

def sign (b : Bool) : ℝ := if b then -1 else 1
def ind (b : Bool) : ℝ := if b then 1 else 0
def orient : List Bool → ℝ
  | [] => 1
  | b::bs => sign b*orient bs

def pull (b : Bool) (z : ℝ) := if b then 1-z/2 else z/2

def pack : List Bool → ℝ → ℝ
  | [], Y => 1/2 + (Y-1/2)/6
  | b::bs, Y => pull b (pack bs Y)

theorem orient_abs (bs : List Bool) : |orient bs|=1 := by
  induction bs with
  | nil => norm_num [orient]
  | cons b bs ih => rw [orient, abs_mul, ih]; cases b <;> norm_num [sign]

theorem orient_square (bs : List Bool) : orient bs * orient bs = 1 := by
  have H := orient_abs bs
  rw [abs_eq (by norm_num)] at H
  rcases H with h|h <;> rw [h] <;> norm_num

theorem pack_add (bs : List Bool) (Y e : ℝ) :
    pack bs (Y+e) = pack bs Y + orient bs*e/(6*2^bs.length) := by
  induction bs with
  | nil => simp [pack,orient]; ring
  | cons b bs ih =>
    cases b <;> simp only [pack,orient,pull,sign,Bool.false_eq_true,↓reduceIte,List.length_cons,
      pow_succ,ih] <;> ring

theorem pack_margin (bs : List Bool) {Y : ℝ} (hy : |Y-1/2| ≤ 21/8) :
    1/(16*2^bs.length) ≤ pack bs Y ∧ pack bs Y ≤ 1-1/(16*2^bs.length) := by
  induction bs with
  | nil => obtain ⟨hl,hu⟩ := abs_le.mp hy; simp [pack]; constructor <;> linarith
  | cons b bs ih =>
    obtain ⟨hl,hu⟩ := ih
    have hp : 0 < (2:ℝ)^bs.length := by positivity
    have ha : (1:ℝ)/(16*(2^bs.length*2)) = (1/(16*2^bs.length))/2 := by ring
    have ha' : 0 ≤ (1:ℝ)/(16*2^bs.length) := by positivity
    cases b <;> simp only [pack,pull,Bool.false_eq_true,↓reduceIte,List.length_cons,pow_succ,ha] <;>
      constructor <;> linarith

theorem tent_pull (b : Bool) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    CW4.tent (pull b s)=s := by
  obtain ⟨h0,h1⟩ := hs
  cases b <;> simp [pull,CW4.tent] <;> split_ifs <;> linarith

theorem plain_pack (bs : List Bool) {Y : ℝ} (hy : |Y-1/2| ≤ 21/8) :
    CW4.tent^[bs.length] (pack bs Y) = 1/2+(Y-1/2)/6 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hl,hu⟩ := pack_margin bs hy
    have hp : 0 ≤ (1:ℝ)/(16*2^bs.length) := by positivity
    rw [List.length_cons,Function.iterate_succ_apply,pack,tent_pull b ⟨by linarith,by linarith⟩,ih]

theorem hat_unit {v p : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    0 ≤ hat v p ∧ hat v p ≤ 1/4 := by
  obtain ⟨h0,h1⟩ := hv; obtain ⟨h2,h3⟩ := hp
  constructor
  · exact le_min (mul_nonneg (by linarith) h2) (mul_nonneg h0 (by linarith))
  · rcases le_total p v with h|h
    · refine (min_le_left _ _).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1),sq_nonneg (v-1/2)]
    · refine (min_le_right _ _).trans ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr h) h0,sq_nonneg (v-1/2)]

theorem gate_at_bit (b : Bool) (bs : List Bool) {v p Y : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (hy : |Y-1/2| ≤ 21/8) :
    gate v p (16*2^bs.length) (pack (b::bs) Y) = ind b * hat v p := by
  obtain ⟨h0,h1⟩ := pack_margin bs hy
  obtain ⟨hm,hM⟩ := hat_unit hv hp
  have hpow : 0 < (2:ℝ)^bs.length := by positivity
  have hpos : 0 < (1:ℝ)/(16*2^bs.length) := by positivity
  cases b
  · simp only [gate,pack,pull,ind,Bool.false_eq_true,↓reduceIte,zero_mul]
    rw [max_eq_right (by linarith),mul_zero,min_eq_right hm]
  · simp only [gate,pack,pull,ind,↓reduceIte,one_mul]
    rw [min_eq_left]
    rw [max_eq_left (by linarith)]
    have H : 1/(16*2^bs.length) ≤ 1-pack bs Y := by linarith
    have H' := (div_le_iff₀ (by positivity : 0<(16:ℝ)*2^bs.length)).mp H
    nlinarith

/-- A successful bit changes only the payload of the unchanged suffix. -/
theorem step_pack (op : BitOp) (b : Bool) (bs : List Bool) {p c Y : ℝ}
    (hv : op.v ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) (hy : |Y-1/2| ≤ 21/8) :
    step bs.length c p op (pack (b::bs) Y) =
      pack bs (Y+orient bs*op.κ*c*ind b*hat op.v p) := by
  obtain ⟨hl,hu⟩ := pack_margin bs hy
  have ha : 0 ≤ (1:ℝ)/(16*2^bs.length) := by positivity
  rw [step,gate_at_bit b bs hv hp hy,pack,tent_pull b ⟨by linarith,by linarith⟩,pack_add]
  have O := orient_square bs
  linear_combination (-(op.κ*c*ind b*hat op.v p)/(6*2^bs.length))*O

/-- Group the bit and its physical pulse row to avoid inconsistent lengths. -/
abbrev Event := Bool × BitOp

def signal (p c : ℝ) : List Event → ℝ
  | [] => 0
  | (b,q)::l => orient (l.map Prod.fst)*q.κ*c*ind b*hat q.v p + signal p c l

def budget (c : ℝ) : List Event → ℝ
  | [] => 0
  | (_,q)::l => |q.κ| *|c|/4+budget c l

theorem budget_nonneg (c : ℝ) (l : List Event) : 0 ≤ budget c l := by
  induction l with
  | nil => simp [budget]
  | cons h t ih => rcases h with ⟨b,q⟩; dsimp [budget]; positivity

theorem scan_pack (l : List Event) {c p Y : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hv : ∀ s ∈ l, s.2.v ∈ Icc (0:ℝ) 1)
    (hy : |Y-1/2| + budget c l ≤ 21/8) :
    scan c p (l.map Prod.snd) (pack (l.map Prod.fst) Y) = 1/2+(Y+signal p c l-1/2)/6 := by
  induction l generalizing Y with
  | nil => simp [scan,pack,signal]
  | cons s l ih =>
    rcases s with ⟨b,q⟩
    have hq := hv (b,q) (by simp)
    have hY : |Y-1/2| ≤ 21/8 := by linarith [budget_nonneg c ((b,q)::l)]
    have hstep := step_pack q b (l.map Prod.fst) (c:=c) hq hp hY
    simp only [List.length_map] at hstep
    simp only [List.map_cons,scan,List.length_map,hstep]
    rw [ih (fun s hs => hv s (by simp [hs]))]
    · simp only [signal]; ring
    · have hh := hat_unit hq hp
      let A := orient (l.map Prod.fst)*q.κ*c*ind b*hat q.v p
      have hA : |A| ≤ |q.κ| *|c|/4 := by
        simp only [A,abs_mul,orient_abs,one_mul, abs_of_nonneg hh.1]
        cases b <;> simp [ind] <;> nlinarith [mul_nonneg (mul_nonneg (abs_nonneg q.κ) (abs_nonneg c))
           (sub_nonneg.mpr hh.2),mul_nonneg (abs_nonneg q.κ) (abs_nonneg c)]
      change |Y+A-1/2| + budget c l ≤ _
      rw [show Y+A-1/2=(Y-1/2)+A by ring]
      dsimp [budget] at hy
      linarith [abs_add_le (Y-1/2) A]

end CW3.DM
