import Std

namespace CWL

/-- The elementary exponential estimate required to choose a constant once per width. -/
private theorem sq_le_pow_shift (n : Nat) : (n + 4)^2 ≤ 2^(n + 4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : (n + 1 + 4)^2 ≤ 2 * (n + 4)^2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
      omega
    calc
      (n + 1 + 4)^2 ≤ 2 * (n + 4)^2 := h
      _ ≤ 2 * 2^(n + 4) := Nat.mul_le_mul_left _ ih
      _ = 2^(n + 1 + 4) := by
        calc
          2 * 2^(n+4) = 2^(n+4)*2 := Nat.mul_comm _ _
          _ = 2^((n+4)+1) := (Nat.pow_succ _ _).symm
          _ = _ := by congr 1

/-- A single quadratic number of samples defeats the entire depth union.
The architecture count here is for networks padded to the fixed width. -/
theorem warren_arch_count_lt (C N : Nat) : ∃ D : Nat, 0 < D ∧ ∀ L : Nat, 1 ≤ L →
    (L+1)*(C*((D*L^2)*(L+1)*N*2^(L*N))*(L+1))^(C*((L+1)*N*(N+1))) < 2^(D*L^2) := by
  let q := C + 2*N + 4
  let w := 2*C*N*(N+1)
  let d := 2*(q+w)+4
  have hcoef : 1+(d+q)*w < 2^d := by
    apply Nat.lt_of_lt_of_le _ (sq_le_pow_shift (2*(q+w)))
    dsimp [d]
    grind +ring
  refine ⟨2^d, Nat.two_pow_pos _, ?_⟩
  intro L hL
  have step (x : Nat) : x ≤ 2^x := Nat.le_of_lt Nat.lt_two_pow_self
  have hL1 : L+1 ≤ 2^L := Nat.lt_two_pow_self
  have unit (x : Nat) : x ≤ x*L := by simpa using Nat.mul_le_mul_left x hL
  let e := C + (d+L*2 + L + N + L*N) + L
  have hbase :
      C*((2^d*L^2)*(L+1)*N*2^(L*N))*(L+1) ≤ 2^e := by
    have b₁ := Nat.mul_le_mul (Nat.le_refl (2^d)) (Nat.pow_le_pow_left (step L) 2)
    have b₂ := Nat.mul_le_mul b₁ hL1
    have b₃ := Nat.mul_le_mul b₂ (step N)
    have b₄ := Nat.mul_le_mul b₃ (Nat.le_refl (2^(L*N)))
    have b₅ := Nat.mul_le_mul (step C) b₄
    have b₆ := Nat.mul_le_mul b₅ hL1
    simpa only [e, Nat.pow_add, Nat.pow_mul] using b₆
  have he : e ≤ (d+q)*L := by
    have := unit C
    have := unit d
    have := unit N
    dsimp [e, q]
    grind +ring
  have hpar : C*((L+1)*N*(N+1)) ≤ w*L := by
    have z : L+1 ≤ 2*L := by omega
    have z' := Nat.mul_le_mul_left C
      (Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_right N z))
    simpa only [w, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using z'
  have hpow := Nat.pow_le_pow_left hbase (C*((L+1)*N*(N+1)))
  have hfirst := Nat.mul_le_mul hL1 hpow
  rw [← Nat.pow_mul, ← Nat.pow_add] at hfirst
  refine Nat.lt_of_le_of_lt hfirst (Nat.pow_lt_pow_right (by decide : 1<2) ?_)
  have hm := Nat.mul_le_mul he hpar
  have hl2 : L ≤ L^2 := by simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using unit L
  have htotal : L + e*(C*((L+1)*N*(N+1))) ≤ (1+(d+q)*w)*L^2 := by
    have h := Nat.add_le_add hl2 hm
    calc
      _ ≤ L^2 + ((d+q)*L)*(w*L) := h
      _ = _ := by
        rw [Nat.add_mul 1 ((d+q)*w) (L^2), Nat.one_mul]
        congr 1
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        ac_rfl
  exact Nat.lt_of_le_of_lt htotal
    (Nat.mul_lt_mul_of_pos_right hcoef (Nat.pow_pos (by omega)  : 0<L^2))

#print axioms warren_arch_count_lt
end CWL
