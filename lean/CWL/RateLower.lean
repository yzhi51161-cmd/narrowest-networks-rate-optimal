import CWL.Capacity
import CWL.Warren
import CWL.Arithmetic
import CWL.Bumps

noncomputable section
namespace CWL

/-- Fixed width: one smooth target defeats every network at the chosen slope and depth. -/
theorem rate_lower (N : ℕ) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ L : ℕ, 1 ≤ L →
      ∃ f : ℝ → ℝ, CW4.UnitC2 f ∧ ∀ n : CW4.Net α 1 1,
        CW4.BoundWidth N n → n.depth ≤ L →
          ∃ t ∈ CW4.seg, c/(L:ℝ)^4 ≤ |n.eval (CW4.vec1 t) 0 - f t| := by
  obtain ⟨b, hb, pack⟩ := bump_shatter
  obtain ⟨D, hD, miss⟩ := not_shatters warren N hN
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  refine ⟨b/(D:ℝ)^2, by positivity, ?_⟩
  intro α _ hα L hL
  have hLpos : 0 < L := by omega
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hLpos
  have hK : 1 ≤ D*L^2 := Nat.mul_pos hD (Nat.pow_pos hLpos)
  obtain ⟨x, hx, hpack⟩ := pack (D*L^2) hK
  obtain ⟨σ, hmiss⟩ := miss α hα.le L hL x
  obtain ⟨f, hf, hm⟩ := hpack σ
  refine ⟨f, hf, ?_⟩
  intro n hn hdepth
  obtain ⟨i, hi⟩ := hmiss n hn hdepth
  let y := n.eval (CW4.vec1 (x i)) 0
  change bit y ≠ σ i at hi
  refine ⟨x i, hx i, ?_⟩
  change (b/(D:ℝ)^2)/(L:ℝ)^4 ≤ |y - f (x i)|
  have scale : (b/(D:ℝ)^2)/(L:ℝ)^4 = b/((D*L^2:ℕ):ℝ)^2 := by
    push_cast
    field_simp
  rw [scale]
  simp only [Nat.cast_mul, Nat.cast_pow]
  have margin := hm i
  cases hs : σ i with
  | false =>
    have hy : 0 ≤ y := by
      by_contra hn'
      exact hi (by simp [bit, hn', hs])
    simp [hs] at margin
    exact le_trans (by linarith only [margin, hy]) (le_abs_self (y-f (x i)))
  | true =>
    have hy : y < 0 := by
      by_contra hn'
      have hy' : 0 ≤ y := le_of_not_gt hn'
      exact hi (by simp [bit, hy', hs])
    simp [hs] at margin
    exact le_trans (by linarith only [margin, hy]) (neg_le_abs (y-f (x i)))

#print axioms rate_lower
end CWL
