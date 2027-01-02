import CW2.MatchedPlan
import CW2.PrefixInverse

noncomputable section
namespace CW2.Matched

/-- The actual detour loader's bend list is matched on precisely the same
row-and-join partition. For every bounded strip the output loader inverse
uses no more than the original 3m one-layer corners. -/
theorem recorded_matched_inverse {α η P : ℝ} (ha : 0<α) (hb : α<1) (hP : 0<P)
    {C : ℕ→ℝ} {m : ℕ} {S : RowLoader α η P C m} (R : Recorded S.tail)
    (hTimes : R.steps.map Bend.time=bendTimes P m) (G : ℝ→ℝ)
    (hrow : ∀ i ≤ m, ∃ s b : ℝ, ∀ X∈Set.Icc (startX P i) (startX P i+P), G X=s*X+b)
    (hgap : ∀ i < m, ∃ s b : ℝ, ∀ X∈Set.Icc (startX P i+P) (startX P (i+1)), G X=s*X+b) :
    ∀ Y≥0, ∀ τ>0, ∃ r>0, ∀ ε>0, ε < r →
      ∃ W : Reversible α, W.cost=3*m ∧
        ∀ X∈Set.Icc 0 (startX P m+P), ∀ y, |y| ≤ Y →
          dist (W.I (S.tail.net.F (X,ε*y))) (X,ε*(y+G X))≤ ε*τ := by
  intro Y hY τ hτ
  obtain ⟨s,b,⟨F⟩⟩ := recorded_prefix_exists ha hb hP R hTimes G hrow hgap
  obtain ⟨r,hr,hh⟩ := inverse_from_prefix ha hb (recordedReference hP R hTimes) F Y hY τ hτ
  refine ⟨r,hr,?_⟩
  intro ε he hε
  obtain ⟨W,hW,_,hI⟩ := hh ε he hε
  refine ⟨W,hW,?_⟩
  intro X hX y hy
  have hx : X∈(physicalGrid P hP m).domain := by
    change X∈Set.Icc 0 ((physicalGrid P hP m).v (3*m+1))
    rw [physicalGrid_end]
    exact hX
  have hh := hI X hx y hy
  rw [recorded_reference_eval hP R hTimes] at hh
  exact hh

end CW2.Matched
