import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer parameter choice for the width-two packing obstruction, with an
explicit all-depth comparison against the desired real rate. -/
namespace CWL.BPack

/-- Round the depth up to a fourth power of a power of two. -/
theorem dyadic_fourth (L : ℕ) (hL : 0 < L) :
    ∃ j : ℕ, L ≤ (2^j)^4 ∧ (2^j)^4 ≤ 16*L := by
  classical
  let p (j : ℕ) := L ≤ (2^j)^4
  have h : ∃ j, p j := by
    refine ⟨L, ?_⟩
    change L ≤ (2^L)^4
    have h₀ : L ≤ 2^L := Nat.le_of_lt Nat.lt_two_pow_self
    have h₁ := Nat.pow_le_pow_right (Nat.two_pow_pos L) (by decide : 1 ≤ 4)
    simpa using h₀.trans (by simpa using h₁)
  let j := Nat.find h
  have hj : p j := Nat.find_spec h
  refine ⟨j,hj,?_⟩
  by_cases hz : j = 0
  · simp [hz]; omega
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hlt : ¬ p i := Nat.find_min h (show i < j by omega)
    change ¬ L ≤ (2^i)^4 at hlt
    rw [hi, Nat.pow_succ 2 i, Nat.mul_pow]
    omega

/-- One common multiplier works at every depth. A grid count at most C M^12
and a fixed-mask trace count at most (K+M^4+2)^(C M^6) fit in half the bits.
The condition on t is the integer-safe form of t ≤ 2 + C M^12 / K. -/
theorem dyadic_parameters (C : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ j : ℕ,
      let M := 2^j
      let m := H*M^7
      let K := 16*m
      ∀ D T t : ℕ, D ≤ C*M^12 → T ≤ (K+M^4+2)^(C*M^6) →
      t*K ≤ 2*K + C*M^12 →
      D*T < 2^(8*m) ∧ t ≤ m := by
  let d := 2*(C+16)
  let H := 2^d
  have hH : 0 < H := Nat.two_pow_pos d
  have hlarge : (C+16)^2 ≤ H := by
    have hh := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n := C+16))) 2
    simpa only [H, d, ← pow_mul, Nat.mul_comm] using hh
  refine ⟨H,hH,?_⟩
  intro j
  let M := 2^j
  let m := H*M^7
  let K := 16*m
  change ∀ D T t : ℕ, D ≤ C*M^12 → T ≤ (K+M^4+2)^(C*M^6) →
    t*K ≤ 2*K + C*M^12 → D*T < 2^(8*m) ∧ t ≤ m
  intro D T t hD hT ht
  have hM : 0 < M := Nat.two_pow_pos j
  have hj : j ≤ M := Nat.le_of_lt Nat.lt_two_pow_self
  have powmono {a b : ℕ} (h : a ≤ b) : M^a ≤ M^b := Nat.pow_le_pow_right hM h
  have hM7 : 1 ≤ M^7 := Nat.pow_pos hM
  have hM17 : M ≤ M^7 := by simpa using powmono (by decide : 1 ≤ 7)
  have hM47 := powmono (by decide : 4 ≤ 7)
  have hbase : K+M^4+2 ≤ 2^(d+5+7*j) := by
    have hupper : K+M^4+2 ≤ (32*H)*M^7 := by
      dsimp only [K,m]
      have hHH : M^7 ≤ H*M^7 := Nat.le_mul_of_pos_left _ hH
      nlinarith
    have heq : (32*H)*M^7 = 2^(d+5+7*j) := by
      dsimp only [H,M]
      rw [pow_add, pow_add, Nat.mul_comm 7 j, Nat.pow_mul]
      ring
    exact heq ▸ hupper
  have hTb := hT.trans (Nat.pow_le_pow_left hbase _)
  rw [← Nat.pow_mul] at hTb
  have hDb : D ≤ 2^(C+12*j) := by
    have h := hD.trans (Nat.mul_le_mul_right (M^12) (Nat.le_of_lt Nat.lt_two_pow_self : C ≤ 2^C))
    simpa only [M, pow_add, ← pow_mul, Nat.mul_comm j 12] using h
  have he := Nat.mul_le_mul hDb hTb
  rw [← Nat.pow_add] at he
  constructor
  · refine he.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) ?_)
    have hcoef : C+12+(d+12)*C < 8*H := by dsimp [d]; nlinarith
    have hs : d+5+7*j ≤ (d+12)*M := by
      have he := Nat.le_mul_of_pos_right (d+5) hM
      nlinarith
    have hs' := Nat.mul_le_mul_right (C*M^6) hs
    have hpre : C+12*j ≤ (C+12)*M^7 := by
      have := Nat.le_mul_of_pos_right C (show 0 < M^7 by positivity)
      nlinarith
    have hprod := Nat.mul_lt_mul_of_pos_right hcoef (show 0 < M^7 by positivity)
    dsimp only [m]
    nlinarith [hpre, hs']
  · have h₁ : C+2 ≤ H := by nlinarith
    have h₂ : C*M^12 ≤ C*M^14 := Nat.mul_le_mul_left _ (powmono (by decide))
    have h₃ : 2*K + C*M^12 ≤ m*K := by
      dsimp only [K,m]
      have hsm : 2 + C*M^7 ≤ H*M^7 := by
        have hhh := Nat.mul_le_mul_right (M^7) h₁
        nlinarith
      have hk : M^7 ≤ 16*(H*M^7) := by
        have hhh := Nat.le_mul_of_pos_left (M^7) hH
        omega
      have hb := Nat.mul_le_mul_left (C*M^7) hk
      have hcc := Nat.mul_le_mul_right (16*(H*M^7)) hsm
      nlinarith only [h₂, hb, hcc]
    exact Nat.le_of_mul_le_mul_right (ht.trans h₃) (show 0<K by dsimp [K,m]; positivity)

#print axioms dyadic_fourth
#print axioms dyadic_parameters
end CWL.BPack
