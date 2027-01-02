import Mathlib

/-! Quantitative, nonsingular-at-the-cusp estimate for one reversible fold.
Coordinates in this file are logical coordinates; Periodic connects the maps
to networks. The error does not require a choice of derivative at the cusp. -/
noncomputable section
namespace CW4

def tent (x : ℝ) : ℝ := if x ≤ 1/2 then 2*x else 2-2*x
def orient (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1/2 then g (tent x) else -g (tent x)

def dd (θ : ℝ) (g : ℝ → ℝ) (x y : ℝ) : ℝ := g (tent x - θ*y)
def replayX (θ : ℝ) (g : ℝ → ℝ) (x y : ℝ) : ℝ := x + θ * dd θ g x y / 2
def replayY (θ : ℝ) (g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  y + (tent (replayX θ g x y) - tent x)/θ

theorem tent_lip (x y : ℝ) : |tent x - tent y| ≤ 2*|x-y| := by
  unfold tent
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x-y), neg_le_abs (x-y)]

theorem tent_unit {x : ℝ} (hx : x ∈ Set.Icc 0 1) : tent x ∈ Set.Icc 0 1 := by
  rcases hx with ⟨hx0,hx1⟩
  unfold tent
  split_ifs <;> constructor <;> linarith

theorem orient_bound {g : ℝ → ℝ} {M : ℝ} (hm : ∀ x, |g x| ≤ M) (x : ℝ) :
    |orient g x| ≤ M := by
  unfold orient
  split_ifs <;> simpa using hm (tent x)

theorem orient_ends {g : ℝ → ℝ} (h0 : g 0 = 0) :
    orient g 0 = 0 ∧ orient g 1 = 0 := by
  norm_num [orient, tent, h0]


/-- Reflection preserves a global Lipschitz bound up to a factor two.
The only cross-branch estimate uses the value at the vertex. -/
theorem orient_lip {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ x y, |g x-g y| ≤ K*|x-y|) (h1 : g 1=0) (x y : ℝ) :
    |orient g x-orient g y| ≤ (2*K)*|x-y| := by
  have hsame : |g (tent x)-g (tent y)| ≤ (2*K)*|x-y| :=
    (hl _ _).trans ((mul_le_mul_of_nonneg_left (tent_lip x y) hK).trans_eq (by ring))
  have hcross (a b : ℝ) (ha : a≤1/2) (hb : 1/2≤b) :
      |g (tent a)+g (tent b)| ≤ (2*K)*|a-b| := by
    have hta : tent a=2*a := if_pos ha
    have htb : tent b=2-2*b := by
      unfold tent; split_ifs with h <;> linarith
    have hl₁ := hl (tent a) 1
    have hl₂ := hl (tent b) 1
    rw [h1,sub_zero,hta,abs_of_nonpos (by linarith : 2*a-1≤0)] at hl₁
    rw [h1,sub_zero,htb,abs_of_nonpos (by linarith : 2-2*b-1≤0)] at hl₂
    rw [abs_of_nonpos (by linarith : a-b≤0)]
    calc
      _ ≤ |g (tent a)| + |g (tent b)| := abs_add_le _ _
      _ ≤ _ := by rw [hta,htb]; nlinarith
  unfold orient
  split_ifs with hx hy hy
  · exact hsame
  · simpa [sub_neg_eq_add] using hcross x y hx (le_of_lt (lt_of_not_ge hy))
  · rw [show -g (tent x)-g (tent y) = -(g (tent y)+g (tent x)) by ring,abs_neg,abs_sub_comm x y]
    exact hcross y x hy (le_of_lt (lt_of_not_ge hx))
  · rw [show -g (tent x) - -g (tent y) = -(g (tent x)-g (tent y)) by ring,abs_neg]; exact hsame

def foldN (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => g
  | n+1 => orient (foldN g n)

/-- Starting from p(u/2), one oriented tent fold doubles the frequency
of an odd periodic wave. It is enough to know the seed on [0,1]. -/
theorem foldN_wave (g p : ℝ → ℝ)
    (hseed : ∀ u ∈ Set.Icc (0:ℝ) 1, g u = p (u/2))
    (hper : ∀ (z:ℝ) (k:ℕ), p (z+k)=p z)
    (hodd : ∀ z : ℝ, p (-z) = -p z) (n : ℕ)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    foldN g n u = p ((2:ℝ)^n*u/2) := by
  induction n generalizing u with
  | zero => simpa [foldN] using hseed u hu
  | succ n ih =>
    rw [foldN,orient]
    split_ifs with h
    · rw [ih _ (tent_unit hu),tent,if_pos h]
      congr 1; ring
    · rw [ih _ (tent_unit hu),tent,if_neg h]
      have hp := hper (-((2:ℝ)^n*u)) (2^n)
      push_cast at hp
      rw [show 2^n*(2-2*u)/2 = -((2:ℝ)^n*u)+(2:ℝ)^n by ring,
          hp,hodd,neg_neg]
      congr 1; ring
private theorem tent_cross {x z θ d : ℝ} (hθ : 0 < θ)
    (hz : z = x + θ*d/2)
    (hc : (x ≤ 1/2 ∧ 1/2 ≤ z) ∨ (z ≤ 1/2 ∧ 1/2 ≤ x)) :
    |tent x - 1| ≤ θ * |d| := by
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self d) (le_of_lt hθ)
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs d) (le_of_lt hθ)
  rcases hc with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
    unfold tent <;> split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

/-- The first coordinate drifts at most θM/2. The second coordinate
converges uniformly even on compact sets crossing the vertex x=1/2. -/
theorem fold_replay_bound (g : ℝ → ℝ) {K M B θ x y : ℝ}
    (hθ : 0 < θ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hm : ∀ a, |g a| ≤ M) (hl : ∀ a b, |g a - g b| ≤ K * |a-b|)
    (hzero : g 1 = 0) (hy : |y| ≤ B) :
    |replayX θ g x y - x| ≤ θ * M/2 ∧
    |replayY θ g x y - (y + orient g x)| ≤ K*θ*(B+2*M) := by
  let d := dd θ g x y
  let z := replayX θ g x y
  have hz : z = x + θ*d/2 := rfl
  have hd : |d| ≤ M := hm _
  have hzx : |z-x| = θ*|d|/2 := by
    rw [hz, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hθ]
    norm_num
  have hr : |d-g (tent x)| ≤ K*θ*B := by
    have hh := hl (tent x-θ*y) (tent x)
    have hq : tent x-θ*y-tent x = -(θ*y) := by ring
    rw [hq,abs_neg,abs_mul,abs_of_pos hθ] at hh
    exact hh.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hy (mul_nonneg hK hθ.le))
  have htarget : K*θ*B ≤ K*θ*(B+2*M) := by nlinarith [mul_nonneg (mul_nonneg hK hθ.le) hM]
  constructor
  · change |z-x| ≤ _
    rw [hzx]
    gcongr
  · change |(y + (tent z-tent x)/θ) - (y+orient g x)| ≤ _
    rw [add_sub_add_left_eq_sub]
    have hincr : |(tent z-tent x)/θ| ≤ |d| := by
      rw [abs_div,abs_of_pos hθ,div_le_iff₀ hθ]
      have h := tent_lip z x
      rw [hzx] at h
      linarith
    have hbad (hc : (x ≤ 1/2 ∧ 1/2 ≤ z) ∨ (z ≤ 1/2 ∧ 1/2 ≤ x)) :
        |(tent z-tent x)/θ - orient g x| ≤ K*θ*(B+2*M) := by
      have hnear := (tent_cross hθ hz hc).trans (mul_le_mul_of_nonneg_left hd hθ.le)
      have hgt := hl (tent x) 1
      rw [hzero,sub_zero] at hgt
      have hgt' := hgt.trans (mul_le_mul_of_nonneg_left hnear hK)
      have ho : |orient g x| = |g (tent x)| := by
        unfold orient; split_ifs <;> simp
      have hd' : |d| ≤ K*θ*B + K*(θ*M) := by
        have ha := abs_add_le (d-g (tent x)) (g (tent x))
        rw [sub_add_cancel] at ha
        linarith
      have ht := abs_sub ( (tent z-tent x)/θ ) (orient g x)
      rw [ho] at ht
      nlinarith
    by_cases hx : x ≤ 1/2
    · by_cases hz' : z ≤ 1/2
      · have hh : (tent z - tent x)/θ = d := by
          rw [tent, if_pos hz', tent, if_pos hx, div_eq_iff (ne_of_gt hθ), hz]
          ring
        rw [hh,orient,if_pos hx]; exact hr.trans htarget
      · exact hbad (Or.inl ⟨hx,le_of_lt (lt_of_not_ge hz')⟩)
    · by_cases hz' : z ≤ 1/2
      · exact hbad (Or.inr ⟨hz',le_of_lt (lt_of_not_ge hx)⟩)
      · have hh : (tent z - tent x)/θ = -d := by
          rw [tent, if_neg hz', tent, if_neg hx, div_eq_iff (ne_of_gt hθ), hz]
          ring
        rw [hh,orient,if_neg hx,neg_sub_neg,abs_sub_comm]
        exact hr.trans htarget

end CW4
