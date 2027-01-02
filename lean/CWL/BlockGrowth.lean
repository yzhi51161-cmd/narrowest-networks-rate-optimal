import CWL.BlockCodes
import Mathlib.Tactic.Ring

noncomputable section
namespace CWL

/-- A conditional first-reset description and the subsequent ordered-cut
description multiply; neither description must work off its conditioning fiber. -/
theorem code_block_combine {A B V Y : Type} {g : A → B} {out : A → V}
    (m n : ℕ)
    (h : ∀ y : B, ∃ first : {a : A // g a = y} → Y,
      Codes first m ∧ ∀ z : Y,
        Codes (fun a : {a : {a : A // g a = y} // first a = z} => out a.val.val) n) :
    ∀ y : B, Codes (fun a : {a : A // g a = y} => out a.val) (m*n) := by
  intro y
  obtain ⟨first,hfirst,hnext⟩ := h y
  exact hfirst.refine hnext

/-- At most M² blocks, each with at most two descriptions of size
base^(C M⁴), plus one initial and one final description. -/
theorem block_budget {M J base : ℕ} (C : ℕ) (hM : 1 ≤ M) (hJ : J ≤ M^2)
    (hb : 1 ≤ base) :
    base^(C*M^4) * (base^(C*M^4) * base^(C*M^4))^J * base^(C*M^4)
      ≤ base^(4*C*M^6) := by
  let e := C*M^4
  change base^e * (base^e * base^e)^J * base^e ≤ _
  rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right hb
  have hm : 1 ≤ M^2 := Nat.one_le_pow _ _ hM
  have he : 2*J+2 ≤ 4*M^2 := by omega
  calc
    (e + (e+e)*J) + e = e*(2*J+2) := by ring
    _ ≤ e*(4*M^2) := Nat.mul_le_mul_left _ he
    _ = 4*C*M^6 := by dsimp [e]; ring

/-- The source type may be the subset of networks for a fixed grid and
fixed discard set. Nothing about the order of those survivors is presumed
here: the two costs below must be supplied on their exact fibers. -/
theorem observed_blocks_le {A V : Type} [Fintype V] {H Y : ℕ → Type}
    (hist : (j : ℕ) → A → H j) (out : A → V) (M J base C : ℕ)
    (hM : 1 ≤ M) (hJ : J ≤ M^2) (hb : 1 ≤ base)
    (hi : Codes (hist 0) (base^(C*M^4)))
    (hstep : ∀ j < J, ∀ y : H j, ∃ first : {a : A // hist j a = y} → Y j,
      Codes first (base^(C*M^4)) ∧ ∀ z : Y j,
      Codes (fun a : {a : {a : A // hist j a = y} // first a = z} =>
          hist (j+1) a.val.val) (base^(C*M^4)))
    (hf : ∀ y : H J, Codes (fun a : {a : A // hist J a = y} => out a.val)
      (base^(C*M^4))) :
    (observed out).card ≤ base^(4*C*M^6) := by
  apply (codes_iff_card ..).1
  apply Codes.mono _ (block_budget C hM hJ hb)
  apply Codes.refine _ hf
  apply codes_steps _ _ _ _ hi
  intro j hj
  exact code_block_combine _ _ (hstep j hj)

/-- Converting a polynomial-list count to the common per-block budget is purely
arithmetic: a polynomial number of tests and linear parameter cost. -/
theorem polytest_budget {base M W D P c b : ℕ} (hb : 1 ≤ base)
    (hW : W*D ≤ base^b) (hP : P ≤ c*M^4) :
    (W*D)^P ≤ base^((b*c)*M^4) := by
  calc
    (W*D)^P ≤ (base^b)^P := Nat.pow_le_pow_left hW _
    _ = base^(b*P) := (Nat.pow_mul ..).symm
    _ ≤ base^((b*c)*M^4) := by
      apply Nat.pow_le_pow_right hb
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left b hP

end CWL
