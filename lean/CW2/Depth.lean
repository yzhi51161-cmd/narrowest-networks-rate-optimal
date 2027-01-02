import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CW2.Depth

def planes (r : ℕ) := 2*(2*r+4+(2*r)/3)

def prefixSize : ℕ → ℕ → ℕ
  | r, 0 => planes r
  | r, k+1 => prefixSize (r+1) k + planes r * 2^(k+1)

def prefixPotential (r : ℕ) : ℕ := 224*(r/3) +
  (if r%3=0 then 180 else if r%3=1 then 248 else 328)

theorem prefix_potential_step (r : ℕ) :
    prefixPotential (r+1)+14*planes r = 2*prefixPotential r := by
  have h : r%3<3 := Nat.mod_lt _ (by decide)
  unfold prefixPotential planes
  split_ifs <;> omega

theorem prefix_potential_bound (r : ℕ) : 14*(r+12)≤prefixPotential r := by
  unfold prefixPotential
  split_ifs <;> omega

theorem prefix_le (r k : ℕ) :
    14*prefixSize r k + prefixPotential (r+k+1) = 2*prefixPotential r * 2^k := by
  induction k generalizing r with
  | zero => simpa [prefixSize,add_comm] using prefix_potential_step r
  | succ k ih =>
    rw [prefixSize,show r+(k+1)+1=r+1+k+1 by omega]
    have h₁ := ih (r+1)
    have hp := prefix_potential_step r
    calc
      _ = (14*prefixSize (r+1) k+prefixPotential (r+1+k+1)) + 14*planes r*2^(k+1) := by ring
      _ = 2*prefixPotential (r+1)*2^k+14*planes r*2^(k+1) := by rw [h₁]
      _ = 2*(prefixPotential (r+1)+14*planes r)*2^k := by rw [pow_succ]; ring
      _ = _ := by rw [hp,pow_succ]; ring

def scan (s : ℕ) : ℕ → ℕ → ℕ
  | r, 0 => planes r*(4*(s+1)+10)+2*planes r*(planes r+1)
  | r, k+1 => scan s (r+1) k
      + planes r * (4*(s+1+prefixSize (r+1) k)+10*2^(k+1))
      + 2*2^(k+1)*planes r*(planes r+1)

def term (r : ℕ) := planes r*(2*prefixPotential (r+1)+70+14*(planes r+1))

def potential (r : ℕ) := 1053696*(r/3)*(r/3) +
  if r%3=0 then 2280320*(r/3)+1379680
  else if r%3=1 then 2948736*(r/3)+2216832
  else 3683456*(r/3)+3365856

theorem potential_step (r : ℕ) :
    potential (r+1)+98*term r = 2*potential r := by
  have he : r=3*(r/3)+r%3 := by omega
  have h : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
  rcases h with h|h|h
  all_goals
    have hr : r=3*(r/3)+_ := he
    unfold potential term prefixPotential planes
    split_ifs <;> try omega
  all_goals
    have e0 : (r+1)/3 = if r%3=2 then r/3+1 else r/3 := by split_ifs <;> omega
    have e1 : (2*r)/3 = 2*(r/3)+(if r%3=2 then 1 else 0) := by split_ifs <;> omega
    simp [h] at e0 e1
    rw [e0,e1]
    generalize hq : r/3 = q at *
    rw [he,h]
    ring

theorem scan_le (s r k : ℕ) (hs : s≤r+k+10) :
    343*scan s r k ≤ potential r * 2^k := by
  induction k generalizing r with
  | zero =>
    have hpay : 14*(s+1)≤prefixPotential (r+1) := by
      have := prefix_potential_bound (r+1)
      omega
    have h₁ : 7*(4*(s+1)+10)≤2*prefixPotential (r+1)+70 := by omega
    have h₂ := Nat.mul_le_mul_left (planes r) h₁
    have h₃ : 7*scan s r 0≤term r := by
      unfold scan term
      calc
        _ = planes r*(7*(4*(s+1)+10))+14*planes r*(planes r+1) := by ring
        _ ≤ planes r*(2*prefixPotential (r+1)+70)+14*planes r*(planes r+1) :=
          Nat.add_le_add_right h₂ _
        _ = _ := by ring
    have h₄ := potential_step r
    have h₅ := Nat.mul_le_mul_left 49 h₃
    simp only [pow_zero,mul_one]
    omega
  | succ k ih =>
    have hp := prefix_le (r+1) k
    have hpay : 14*(s+1)≤prefixPotential (r+1+k+1) := by
      have := prefix_potential_bound (r+1+k+1)
      omega
    have haddr : 14*(s+1+prefixSize (r+1) k)≤prefixPotential (r+1)*2^(k+1) := by
      rw [pow_succ]
      rw [show 2*prefixPotential (r+1)*2^k=prefixPotential (r+1)*(2^k*2) by ring] at hp
      omega
    have hcost : 7*(4*(s+1+prefixSize (r+1) k)+10*2^(k+1))≤
        (2*prefixPotential (r+1)+70)*2^(k+1) := by
      calc
        _ = 2*(14*(s+1+prefixSize (r+1) k))+70*2^(k+1) := by ring
        _ ≤ 2*(prefixPotential (r+1)*2^(k+1))+70*2^(k+1) := by omega
        _ = _ := by ring
    have hmul := Nat.mul_le_mul_left (planes r) hcost
    have hpart : 7*(planes r*(4*(s+1+prefixSize (r+1) k)+10*2^(k+1))
      +2*2^(k+1)*planes r*(planes r+1)) ≤ term r*2^(k+1) := by
      unfold term
      calc
        _ = planes r*(7*(4*(s+1+prefixSize (r+1) k)+10*2^(k+1)))
              +14*2^(k+1)*planes r*(planes r+1) := by ring
        _ ≤ planes r*((2*prefixPotential (r+1)+70)*2^(k+1))
              +14*2^(k+1)*planes r*(planes r+1) := Nat.add_le_add_right hmul _
        _ = _ := by ring
    have hpart' := Nat.mul_le_mul_left 49 hpart
    have hi := ih (r+1) (by omega)
    have hv := potential_step r
    calc
      _ = 343*scan s (r+1) k+49*(7*(planes r*(4*(s+1+prefixSize (r+1) k)+10*2^(k+1))
      +2*2^(k+1)*planes r*(planes r+1))) := by rw [scan]; ring
      _ ≤ potential (r+1)*2^k+49*(term r*2^(k+1)) := Nat.add_le_add hi hpart'
      _ = (potential (r+1)+98*term r)*2^k := by rw [pow_succ]; ring
      _ = _ := by rw [hv,pow_succ]; ring

theorem budget (s R : ℕ) (hs : s≤R+10) : scan s 0 R≤4023*2^R := by
  have h := scan_le s 0 R (by omega)
  norm_num [potential] at h
  omega

end CW2.Depth
