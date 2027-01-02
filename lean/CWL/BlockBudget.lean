import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Basic

namespace CWL

/-- Single-block inequalities with explicit, depth-independent integer constants. -/
theorem dyadic_unit_bounds (C Q M K : ℕ) (hM : 0 < M) :
    let D := M^4
    let k := M^2
    let B := K+D+2
    (C*(K*(k*(2*2)))*(D+1))^(C*((D+1)*(2*3))) ≤ B^((12*C*(C+5))*D) ∧
    (4*(K+1))^(Q*k^2) ≤ B^((3*Q)*D) := by
  let E := 12*C*(C+5)
  let D := M^4
  let k := M^2
  let B := K+D+2
  let R := (C*(K*(k*(2*2)))*(D+1))^(C*((D+1)*(2*3)))
  have hD : 0 < D := Nat.pow_pos hM
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hBpos : 0 < B := by omega
  have hkD : k ≤ D := Nat.pow_le_pow_right hM (by decide : 2 ≤ 4)
  have hfour : 2*2 ≤ B^2 := Nat.pow_le_pow_left hB 2
  have hC : C ≤ B^C := (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hB C)
  have hrbase : C*(K*(k*(2*2)))*(D+1) ≤ B^(C+5) := by
    calc
      _ ≤ B^C*(B*(B*B^2))*B := Nat.mul_le_mul (Nat.mul_le_mul hC
        (Nat.mul_le_mul (by dsimp [B]; omega) (Nat.mul_le_mul (by dsimp [B]; omega) hfour)))
        (by dsimp [B]; omega)
      _ = _ := by rw [pow_add]; ring
  have hr : R ≤ B^(E*D) := by
    apply (Nat.pow_le_pow_left hrbase (C*((D+1)*(2*3)))).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right hBpos
    have h := Nat.mul_le_mul_left (6*(C+5)*C) (show D+1 ≤ 2*D by omega)
    dsimp [E]
    nlinarith only [h]
  have hcutbase : 4*(K+1) ≤ B^3 := by
    calc
      _ ≤ B^2*B := Nat.mul_le_mul hfour (by dsimp [B]; omega)
      _ = _ := by ring
  have hcuts : (4*(K+1))^(Q*k^2) ≤ B^((3*Q)*D) := by
    apply (Nat.pow_le_pow_left hcutbase (Q*k^2)).trans
    rw [← pow_mul]
    apply le_of_eq
    congr 1
    dsimp [k,D]
    ring
  exact ⟨hr,hcuts⟩

/-- Includes the last short block: actual depth and block length may be smaller. -/
theorem firstReset_and_cuts_budget (C Q M K L k : ℕ) (hC : 0 < C) (hK : 0 < K)
    (hM : 0 < M) (hL : L ≤ M^4) (hk : k ≤ M^2) :
    (C*(K*(k*(2*2)))*(L+1))^(C*((L+1)*(2*3))) ≤
       (K+M^4+2)^((12*C*(C+5))*M^4) ∧
    (4*(K+1))^(Q*k^2) ≤ (K+M^4+2)^((3*Q)*M^4) := by
  obtain ⟨hr,hcut⟩ := dyadic_unit_bounds C Q M K hM
  constructor
  · apply le_trans _ hr
    have hb := Nat.mul_le_mul
      (Nat.mul_le_mul_left C (Nat.mul_le_mul_left K (Nat.mul_le_mul_right (2*2) hk)))
      (Nat.add_le_add_right hL 1)
    have he := Nat.mul_le_mul_left C (Nat.mul_le_mul_right (2*3) (Nat.add_le_add_right hL 1))
    exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) he)
  · apply le_trans _ hcut
    exact Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hk 2))

/-- Integer normalization for a width-two trace count at depth at most M^4:
M^2 blocks, at most one polynomial reset count per block and one final readout,
plus Q times M^4 cut choices per block. No logarithms or asymptotics. -/
theorem dyadic_block_budget (C G Q : ℕ) : ∃ A : ℕ, ∀ M K : ℕ, 0 < M →
    let D := M^4
    let k := M^2
    let B := K+D+2
    let R := (C*(K*(k*(2*2)))*(D+1))^(C*((D+1)*(2*3)))
    B^(G*D) * (R*(4*(K+1))^(Q*k^2))^k * R ≤ B^(A*M^6) := by
  let E := 12*C*(C+5)
  refine ⟨G+2*E+3*Q, ?_⟩
  intro M K hM
  let D := M^4
  let k := M^2
  let B := K+D+2
  let R := (C*(K*(k*(2*2)))*(D+1))^(C*((D+1)*(2*3)))
  change B^(G*D) * (R * (4*(K+1))^(Q*k^2))^k * R ≤ B^((G+2*E+3*Q)*M^6)
  have hBpos : 0 < B := by dsimp [B]; omega
  have hD6 : D ≤ M^6 := Nat.pow_le_pow_right hM (by decide : 4 ≤ 6)
  obtain ⟨hr,hcuts⟩ := dyadic_unit_bounds C Q M K hM
  have hblock : R*(4*(K+1))^(Q*k^2) ≤ B^((E+3*Q)*D) := by
    calc
      _ ≤ B^(E*D)*B^((3*Q)*D) := Nat.mul_le_mul hr hcuts
      _ = _ := by rw [← pow_add]; congr 1; ring
  have hblocks : (R*(4*(K+1))^(Q*k^2))^k ≤ B^((E+3*Q)*M^6) := by
    apply (Nat.pow_le_pow_left hblock k).trans
    rw [← pow_mul]
    apply le_of_eq
    congr 1
    dsimp [k,D]
    ring
  have hg : B^(G*D) ≤ B^(G*M^6) := Nat.pow_le_pow_right hBpos (Nat.mul_le_mul_left G hD6)
  have hf := hr.trans (Nat.pow_le_pow_right hBpos (Nat.mul_le_mul_left E hD6))
  calc
    _ ≤ B^(G*M^6)*B^((E+3*Q)*M^6)*B^(E*M^6) := Nat.mul_le_mul (Nat.mul_le_mul hg hblocks) hf
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring

#print axioms firstReset_and_cuts_budget
#print axioms dyadic_block_budget
end CWL
