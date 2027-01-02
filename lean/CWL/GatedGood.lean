import CWL.TraceBudget

/-! The family of physical traces may require distinct endpoint images.
The good predicate remains defined for every parameter array. -/
noncomputable section
namespace CWL
open CW4 Set
def DistinctEnds {L : ℕ} (w : Coord 2 L → ℝ) : Prop :=
  scalarTwo w 0 ≠ scalarTwo w 1

def gatedGood (C : ℕ)
    (F : ∀ (L : ℕ) (w : Coord 2 L → ℝ),
      DistinctEnds w → TraceFamily (weights w) L C)
    (L : ℕ) (w : Coord 2 L → ℝ) (_ε x : ℝ) : Prop :=
  ∃ h : DistinctEnds w, traceGood (F L w h) x

theorem good_has_distinct_ends {C : ℕ}
    {F : ∀ (L : ℕ) (w : Coord 2 L → ℝ),
      DistinctEnds w → TraceFamily (weights w) L C}
    {L : ℕ} {w : Coord 2 L → ℝ} {ε x : ℝ} (h : gatedGood C F L w ε x) :
    DistinctEnds w := h.choose

theorem gatedGood_badIntervals (C : ℕ)
    (F : ∀ (L : ℕ) (w : Coord 2 L → ℝ),
      DistinctEnds w → TraceFamily (weights w) L C)
    (L : ℕ) (ε : ℝ) (w : Coord 2 L → ℝ)
    (_hL : 0 < L) (hε : 0 < ε) (he : ε < 1/16)
    (hf : ∀ x ∈ seg, ∀ y ∈ seg, x ≤ y →
      scalarTwo w x = scalarTwo w y → y-x ≤ 16*ε) :
    ∃ (J : ℕ) (a b : Fin J → ℝ),
      J ≤ (16*C)*L^3 ∧ (∀ j, a j ≤ b j) ∧
      (∑ j : Fin J, (b j-a j)) ≤ ((16*C:ℕ):ℝ)*(L:ℝ)^3*ε ∧
      ∀ x ∈ seg, (∀ j, x ∉ Icc (a j) (b j)) → gatedGood C F L w ε x := by
  have hEnds : DistinctEnds w := by
    intro h
    have H := hf 0 (by simp [seg]) 1 (by simp [seg]) zero_le_one h
    linarith
  obtain ⟨J,a,b,hJ,hab,hLen,hAvoid⟩ := trace_badIntervals (F L w hEnds) hε.le hf
  exact ⟨J,a,b,hJ,hab,hLen,fun x hx he => ⟨hEnds,hAvoid x hx he⟩⟩

/-- The state-survivor property holds on every fixed trace even absent a
short-fiber assumption; the latter was needed only for total length. -/
theorem traceGood_retained {W : ℕ → Row 2} {L C : ℕ} (F : TraceFamily W L C)
    (j : ℕ) (hj : j ≤ L) {x : ℝ} (hx : traceGood F x) :
    x ∈ F.retained j := by
  have h (k : ℕ) (hk : k ≤ L) : seg ⊆ F.retained k ∪ spanUnion (erasedInputs F.lost k) := by
    induction k with
    | zero => rw [F.start]; exact subset_union_left
    | succ k ih =>
      intro t ht
      have hUnion : spanUnion (erasedInputs F.lost (k+1)) =
          spanUnion (erasedInputs F.lost k) ∪ spanUnion (F.lost k) := by
        rw [erasedInputs]
        ext y
        simp only [spanUnion,mem_setOf_eq,List.mem_append,mem_union]
        aesop
      rw [hUnion]
      rcases ih (by omega) ht with hu|hu
      · rcases F.cover k (by omega) hu with hv|hv
        · exact Or.inl hv
        · exact Or.inr (Or.inr hv)
      · exact Or.inr (Or.inl hu)
  rcases h j hj hx.1 with h|h
  · exact h
  · exact False.elim (hx.2 (erasedInputs_mono F.lost hj h))

theorem traceGood_injective {W : ℕ → Row 2} {L C : ℕ} (F : TraceFamily W L C)
    (j : ℕ) (hj : j ≤ L) :
    InjOn (layerState W j) {x | traceGood F x} := by
  cases j with
  | zero =>
    intro a ha b hb he
    simpa [layerState,run,inputTwo] using congrFun he (0 : Fin 2)
  | succ j =>
    apply (F.injective j (by omega)).mono
    intro x hx
    exact ⟨traceGood_retained F _ hj hx,fun h => hx.2 (erasedInputs_mono F.lost hj h)⟩

#print axioms gatedGood_badIntervals
#print axioms traceGood_injective
end CWL
