import Mathlib

/-! A planar Poincaré–Miranda theorem, by a finite grid flux argument. -/

noncomputable section
namespace CW4
open Set
open scoped BigOperators
set_option maxHeartbeats 800000

/-- On a grid mark the signs of two components with 0 or 1.
If either label is constant in each cell, the specified boundary labels
are impossible: the flux (change of first label times both second labels)
has zero circulation in every cell, but nonzero boundary circulation. -/
private theorem no_grid (n : ℕ) (A B : ℕ → ℕ → ℝ)
    (hL : ∀ j ≤ n, A 0 j = 0) (hR : ∀ j ≤ n, A n j = 1)
    (hB : ∀ i ≤ n, B i 0 = 0) (hT : ∀ i ≤ n, B i n = 1)
    (hcell : ∀ i < n, ∀ j < n,
      (A (i+1) j = A i j ∧ A i (j+1) = A i j ∧ A (i+1) (j+1) = A i j) ∨
      (B (i+1) j = B i j ∧ B i (j+1) = B i j ∧ B (i+1) (j+1) = B i j)) :
    False := by
  let G (i j : ℕ) : ℝ := (A (i+1) j - A i j) * B i j * B (i+1) j
  let H (i j : ℕ) : ℝ := (A i (j+1) - A i j) * B i j * B i (j+1)
  have square (i j : ℕ) (hi : i < n) (hj : j < n) :
      G i j + H (i+1) j = H i j + G i (j+1) := by
    rcases hcell i hi j hj with ⟨e₁,e₂,e₃⟩ | ⟨e₁,e₂,e₃⟩
    · simp [G, H, e₁, e₂, e₃]
    · simp only [G, H, e₁, e₂, e₃]
      ring
  have row (j : ℕ) (hj : j < n) (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.range k, G i j) + H k j =
      H 0 j + ∑ i ∈ Finset.range k, G i (j+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := square k j (by omega) hj
      have e' := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have row_eq (j : ℕ) (hj : j < n) :
      ∑ i ∈ Finset.range n, G i j = ∑ i ∈ Finset.range n, G i (j+1) := by
    have e := row j hj n le_rfl
    have hl : H 0 j = 0 := by simp [H, hL j (by omega), hL (j+1) (by omega)]
    have hr : H n j = 0 := by simp [H, hR j (by omega), hR (j+1) (by omega)]
    rw [hl, hr, add_zero, zero_add] at e
    exact e
  have bot : ∑ i ∈ Finset.range n, G i 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [G, hB i (by omega)]
  have top (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ Finset.range k, G i n = A k n - A 0 n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [G, hT k (by omega), hT (k+1) (by omega), mul_one]
      ring
  have flux (j : ℕ) (hj : j ≤ n) :
      ∑ i ∈ Finset.range n, G i j = 0 := by
    induction j with
    | zero => exact bot
    | succ j ih =>
      rw [← row_eq j (by omega)]
      exact ih (by omega)
  have e := top n le_rfl
  rw [flux n le_rfl, hR n le_rfl, hL n le_rfl] at e
  norm_num at e

private def sign01 (a : ℝ) : ℝ := if 0 < a then 1 else 0

private theorem sign01_stable {a b ε : ℝ} (he : 0 < ε) (ha : ε ≤ |a|)
    (hb : |b-a| < ε) : sign01 b = sign01 a := by
  rcases abs_lt.mp hb with ⟨h₁,h₂⟩
  by_cases h : 0 < a
  · rw [abs_of_pos h] at ha
    have hb' : 0 < b := by linarith
    simp [sign01, h, hb']
  · have h' : a ≤ 0 := le_of_not_gt h
    rw [abs_of_nonpos h'] at ha
    have hb' : ¬ 0 < b := by linarith
    simp [sign01, h, hb']

/-- A continuous field on a square pointing out on each pair of opposite
sides has a zero. The proof requires no Brouwer or winding-number axiom. -/
theorem poincare_miranda₂ (F : ℝ × ℝ → ℝ × ℝ) (r : ℝ) (hr : 0 < r)
    (hF : Continuous F)
    (hL : ∀ t ∈ Icc (-r) r, (F (-r,t)).1 < 0)
    (hR : ∀ t ∈ Icc (-r) r, 0 < (F (r,t)).1)
    (hB : ∀ t ∈ Icc (-r) r, (F (t,-r)).2 < 0)
    (hT : ∀ t ∈ Icc (-r) r, 0 < (F (t,r)).2) :
    ∃ x ∈ Icc (-r) r, ∃ y ∈ Icc (-r) r, F (x,y) = (0,0) := by
  classical
  by_contra hzero
  have hn (x y : ℝ) (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r) :
      F (x,y) ≠ (0,0) := by
    intro e
    exact hzero ⟨x,hx,y,hy,e⟩
  let K : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(0,0), ⟨⟨by linarith, hr.le⟩, ⟨by linarith, hr.le⟩⟩⟩
  obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne hF.norm.continuousOn
  let ε := ‖F p‖
  have hε : 0 < ε := by
    apply norm_pos_iff.mpr
    exact hn p.1 p.2 hp.1 hp.2
  have hsep (q : ℝ × ℝ) (hq : q ∈ K) :
      ε ≤ |(F q).1| ∨ ε ≤ |(F q).2| := by
    have hq' := (isMinOn_iff.1 hmin) q hq
    simpa [ε, Prod.norm_def, Real.norm_eq_abs, le_max_iff] using hq'
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  obtain ⟨n,hn'⟩ := exists_nat_gt (max 1 (2*r/δ))
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn'
  have hn0 : (0 : ℝ) < n := by linarith
  have hstep : 2*r/(n:ℝ) < δ := by
    apply (div_lt_iff₀ hn0).2
    have he := (div_lt_iff₀ hδ).1 (lt_of_le_of_lt (le_max_right _ _) hn')
    simpa [mul_comm] using he
  let t (i : ℕ) : ℝ := -r+2*r*(i:ℝ)/(n:ℝ)
  have ht0 : t 0 = -r := by simp [t]
  have htn : t n = r := by
    dsimp [t]
    rw [mul_div_cancel_right₀ _ hn0.ne']
    ring
  have ht (i : ℕ) (hi : i ≤ n) : t i ∈ Icc (-r) r := by
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
    refine ⟨?_, ?_⟩
    · dsimp [t]
      have he : 0 ≤ 2*r*(i:ℝ)/(n:ℝ) := by positivity
      linarith
    · dsimp [t]
      have he : 2*r*(i:ℝ)/(n:ℝ) ≤ 2*r := by
        apply (div_le_iff₀ hn0).2
        exact mul_le_mul_of_nonneg_left hi' (by positivity)
      linarith
  have htd (i : ℕ) : dist (t (i+1)) (t i) < δ := by
    have he : t (i+1) - t i = 2*r/(n:ℝ) := by
      dsimp [t]
      push_cast
      ring
    rw [Real.dist_eq, he, abs_of_pos (by positivity : 0 < 2*r/(n:ℝ))]
    exact hstep
  let z (i j : ℕ) : ℝ × ℝ := (t i,t j)
  have hz (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) : z i j ∈ K := ⟨ht i hi, ht j hj⟩
  have near (i j a b : ℕ) (hi : i < n) (hj : j < n)
      (ha : a ≤ 1) (hb : b ≤ 1) :
      dist (F (z (i+a) (j+b))) (F (z i j)) < ε := by
    apply hclose _ (hz _ _ (by omega) (by omega)) _ (hz _ _ (by omega) (by omega))
    rw [Prod.dist_eq, max_lt_iff]
    change dist (t (i+a)) (t i) < δ ∧ dist (t (j+b)) (t j) < δ
    constructor
    · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · simpa using hδ
      · exact htd i
    · rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simpa using hδ
      · exact htd j
  let A (i j : ℕ) := sign01 (F (z i j)).1
  let B (i j : ℕ) := sign01 (F (z i j)).2
  apply no_grid n A B
  · intro j hj
    have hh := hL (t j) (ht j hj)
    simp [A, z, ht0, sign01, not_lt_of_ge hh.le]
  · intro j hj
    have hh := hR (t j) (ht j hj)
    simp [A, z, htn, sign01, hh]
  · intro i hi
    have hh := hB (t i) (ht i hi)
    simp [B, z, ht0, sign01, not_lt_of_ge hh.le]
  · intro i hi
    have hh := hT (t i) (ht i hi)
    simp [B, z, htn, sign01, hh]
  · intro i hi j hj
    rcases hsep (z i j) (hz _ _ hi.le hj.le) with h | h
    · left
      have step (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
          A (i+a) (j+b) = A i j := by
        apply sign01_stable hε h
        have he := near i j a b hi hj ha hb
        simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq] at he
        exact he.1
      exact ⟨by simpa using step 1 0 (by omega) (by omega),
        by simpa using step 0 1 (by omega) (by omega),
        step 1 1 (by omega) (by omega)⟩
    · right
      have step (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
          B (i+a) (j+b) = B i j := by
        apply sign01_stable hε h
        have he := near i j a b hi hj ha hb
        simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq] at he
        exact he.2
      exact ⟨by simpa using step 1 0 (by omega) (by omega),
        by simpa using step 0 1 (by omega) (by omega),
        step 1 1 (by omega) (by omega)⟩

#print axioms poincare_miranda₂
end CW4
