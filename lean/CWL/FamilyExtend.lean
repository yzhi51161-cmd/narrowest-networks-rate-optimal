import CWL.TraceBudget

/-! Inductive assembly of per-layer physical traces. This contains no
assertion of existence of the geometry certificate at a new layer. -/
noncomputable section
namespace CWL
open Set CW4

def TraceFamily.zero (W : ℕ → Row 2) (C : ℕ) : TraceFamily W 0 C where
  retained := fun _ => seg
  lost := fun _ => []
  start := rfl
  cover := by simp
  valid := by simp
  injective := by simp
  count := by simp

private lemma erasedInputs_congr {A B : ℕ → InputSpans} (j : ℕ)
    (h : ∀ k < j, A k = B k) : erasedInputs A j = erasedInputs B j := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [erasedInputs,erasedInputs,h k (by omega),ih (fun j hj => h j (by omega))]

private lemma spanUnion_append_here (A B : InputSpans) :
    spanUnion (A++B) = spanUnion A ∪ spanUnion B := by
  ext x
  simp only [spanUnion,mem_setOf_eq,List.mem_append,mem_union]
  aesop

private def extendLost (A : ℕ → InputSpans) (j : ℕ) (P : InputSpans) (k : ℕ) :=
  if k=j then P else A k

private def extendRetained (K : ℕ → Set ℝ) (j : ℕ) (P : Set ℝ) (k : ℕ) :=
  if k=j+1 then P else K k

/-- Extend a witnessed trace by one genuine stack transition. All earlier
retained domains and losses are literally preserved. -/
def TraceFamily.extend {W : ℕ → Row 2} {j C : ℕ}
    (F : TraceFamily W j C) (K : Set ℝ)
    (Q : PrunedLayer (layerState W (j+1)) (F.retained j) K
          (spanUnion (erasedInputs F.lost j)))
    (hCount : Q.lost.length ≤ C*(j+1)^2) : TraceFamily W (j+1) C where
  retained := extendRetained F.retained j K
  lost := extendLost F.lost j Q.lost
  start := by simp [extendRetained,F.start]
  cover := by
    intro k hk
    by_cases h : k=j
    · subst k
      simpa [extendRetained,extendLost] using Q.cover
    · have hk' : k<j := by omega
      have h₁ : k ≠ j+1 := by omega
      have h₂ : k+1 ≠ j+1 := by omega
      simpa [extendRetained,extendLost,h₁,h₂,h] using F.cover k hk'
  valid := by
    intro k hk ab hab
    by_cases h : k=j
    · subst k
      exact Q.valid ab (by simpa [extendLost] using hab)
    · exact F.valid k (by omega) ab (by simpa [extendLost,h] using hab)
  injective := by
    intro k hk
    have he (k' : ℕ) (hk' : k' ≤ j) :
        erasedInputs (extendLost F.lost j Q.lost) k' = erasedInputs F.lost k' := by
      apply erasedInputs_congr
      intro i hi
      simp [extendLost,show i ≠ j by omega]
    by_cases h : k=j
    · subst k
      rw [extendRetained,if_pos rfl,erasedInputs,he j le_rfl,extendLost,if_pos rfl,
        spanUnion_append_here]
      exact Q.survivors_injective
    · have hk' : k<j := by omega
      rw [he (k+1) (by omega)]
      simpa [extendRetained,show k+1 ≠ j+1 by omega,h] using F.injective k hk'
  count := by
    intro k hk
    by_cases h : k=j
    · subst k
      simpa [extendLost] using hCount
    · simpa [extendLost,h] using F.count k (by omega)

theorem extend_latest_retained {W : ℕ → Row 2} {j C : ℕ}
    (F : TraceFamily W j C) (K : Set ℝ)
    (Q : PrunedLayer (layerState W (j+1)) (F.retained j) K
      (spanUnion (erasedInputs F.lost j))) (hCount : Q.lost.length ≤ C*(j+1)^2) :
    (F.extend K Q hCount).retained (j+1) = K := by
  simp [TraceFamily.extend,extendRetained]

theorem extend_previous_retained {W : ℕ → Row 2} {j C k : ℕ} (hk : k ≤ j)
    (F : TraceFamily W j C) (K : Set ℝ)
    (Q : PrunedLayer (layerState W (j+1)) (F.retained j) K
      (spanUnion (erasedInputs F.lost j))) (hCount : Q.lost.length ≤ C*(j+1)^2) :
    (F.extend K Q hCount).retained k = F.retained k := by
  simp [TraceFamily.extend,extendRetained,show k ≠ j+1 by omega]

theorem extend_latest_bad {W : ℕ → Row 2} {j C : ℕ}
    (F : TraceFamily W j C) (K : Set ℝ)
    (Q : PrunedLayer (layerState W (j+1)) (F.retained j) K
      (spanUnion (erasedInputs F.lost j))) (hCount : Q.lost.length ≤ C*(j+1)^2) :
    spanUnion (erasedInputs (F.extend K Q hCount).lost (j+1)) =
      spanUnion (erasedInputs F.lost j) ∪ spanUnion Q.lost := by
  change spanUnion (erasedInputs (extendLost F.lost j Q.lost) (j+1)) = _
  rw [erasedInputs,spanUnion_append_here,extendLost,if_pos rfl]
  congr 2
  apply erasedInputs_congr
  intro k hk
  simp [extendLost,show k ≠ j by omega]

#print axioms TraceFamily.extend
end CWL
