import CW4.Basic

/-! An unconditional uniform lower bound below the output dimension. -/
noncomputable section
namespace CW4
open Set

/-- On the unit interval a polynomial can always be scaled into the target ball. -/
theorem scale_polynomial (p : Polynomial ℝ) :
    ∃ c : ℝ, 0 < c ∧ UnitC2 (fun x => c * p.eval x) := by
  let major := fun x : ℝ => |p.eval x| + |p.derivative.eval x| +
    |p.derivative.derivative.eval x|
  have hcont : Continuous major :=
    (p.continuous.abs.add p.derivative.continuous.abs).add
      p.derivative.derivative.continuous.abs
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0, by simp⟩) hcont.continuousOn
  let M := 1 + major z
  have hM : 0 < M := by dsimp [M, major]; positivity
  refine ⟨M⁻¹, inv_pos.mpr hM, (fun x => M⁻¹ * p.derivative.eval x),
    (fun x => M⁻¹ * p.derivative.derivative.eval x),
    (continuous_const.mul p.derivative.derivative.continuous).continuousOn, ?_⟩
  intro x hx
  refine ⟨((p.hasDerivAt x).const_mul _).hasDerivWithinAt,
    ((p.derivative.hasDerivAt x).const_mul _).hasDerivWithinAt, ?_⟩
  have hmaj : major x ≤ major z := (isMaxOn_iff.1 hmax) x hx
  have bound (a : ℝ) (ha : |a| ≤ major x) : |M⁻¹ * a| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM), inv_mul_eq_div]
    apply (div_le_one hM).mpr
    dsimp [M]
    linarith
  refine ⟨bound _ ?_, bound _ ?_, bound _ ?_⟩ <;> dsimp [major] <;>
    linarith [abs_nonneg (p.eval x), abs_nonneg (p.derivative.eval x),
      abs_nonneg (p.derivative.derivative.eval x)]

/-- The bottleneck applies also when the last affine layer takes the scalar input directly. -/
theorem no_full_simplex {α : ℝ} {i m N : ℕ} (n : Net α i m)
    (hn : BoundWidth N n) (hN : N < m) (hi : i < m)
    (x : Fin (m+1) → V i) :
    ¬ AffineIndependent ℝ (fun k => n.eval (x k)) := by
  induction n with
  | out A =>
    intro H
    have hh := (AffineIndependent.of_comp A H).card_le_finrank_succ
    have hs := (vectorSpan ℝ (Set.range x)).finrank_le
    simp [V] at hh hs
    omega
  | @layer i h o A n ih =>
    have hh : h ≤ N := hn h (by simp [Net.widths])
    exact ih (fun d hd => hn d (by simp [Net.widths, hd])) hN (lt_of_le_of_lt hh hN)
      (fun k => act α (A (x k)))

/-- Polynomial interpolation through an affine basis; the basis need not be chosen explicitly. -/
theorem independent_samples (m : ℕ) :
    ∃ f : Fin m → ℝ → ℝ, (∀ j, UnitC2 (f j)) ∧
      ∃ s : Fin (m+1) → ℝ, (∀ k, s k ∈ seg) ∧
        AffineIndependent ℝ (fun k j => f j (s k)) := by
  classical
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin (m+1)) ℝ (V m)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp)
  let s (k : Fin (m+1)) : ℝ := (k.val : ℝ) / (m+1:ℕ)
  have hpos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hs : Function.Injective s := by
    intro k l e
    apply Fin.ext
    have h : (k.val : ℝ) = (l.val : ℝ) := (div_left_inj' hpos.ne').mp e
    exact_mod_cast h
  have hsI (k) : s k ∈ seg := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
    exact_mod_cast k.isLt.le
  let p (j : Fin m) := Lagrange.interpolate Finset.univ s (fun k => b k j)
  have hp (j k) : (p j).eval (s k) = b k j :=
    Lagrange.eval_interpolate_at_node _ hs.injOn (Finset.mem_univ k)
  choose c hc hc2 using fun j => scale_polynomial (p j)
  let f (j : Fin m) (x : ℝ) := c j * (p j).eval x
  refine ⟨f, hc2, s, hsI, ?_⟩
  let undo : V m →ₗ[ℝ] V m :=
    LinearMap.pi fun j : Fin m => (c j)⁻¹ • LinearMap.proj j
  apply AffineIndependent.of_comp undo.toAffineMap
  convert b.ind using 1
  funext k j
  change (c j)⁻¹ * (c j * (p j).eval (s k)) = b k j
  rw [← mul_assoc, inv_mul_cancel₀ (hc j).ne', one_mul, hp]

/-- (B): a fixed smooth curve and radius work for every slope, depth, and width below m. -/
theorem lower : LowerStatement := by
  intro m hm
  obtain ⟨f, hf, s, hs, hind⟩ := independent_samples m
  let table : Fin (m+1) → V m := fun k j => f j (s k)
  let U : Set (Fin (m+1) → V m) := {p | AffineIndependent ℝ p}
  have ho : IsOpen U := isOpen_setOf_affineIndependent
  obtain ⟨c, hc, hball⟩ := Metric.isOpen_iff.1 ho table hind
  refine ⟨c, hc, f, hf, ?_⟩
  intro α _ _ N hN n hn
  by_contra! h
  let imageTable : Fin (m+1) → V m := fun k => n.eval (vec1 (s k))
  have hem : imageTable ∈ Metric.ball table c := by
    apply (dist_pi_lt_iff hc).2
    intro k
    apply (dist_pi_lt_iff hc).2
    intro j
    simpa [imageTable, table, Real.dist_eq] using h (s k) (hs k) j
  exact no_full_simplex n hn hN (by omega) (fun k => vec1 (s k)) (hball hem)

#print axioms lower
end CW4
