import CW2.MatchedAdvance
import CW2.PhysicalGrid

noncomputable section
namespace CW2.Matched

/-- Every affine graph on the existing bend partition has a matched finite
loader family, with the same number of actual layers and no extra cuts. -/
theorem matched_prefix_exists {α : ℝ} (ha : 0<α) (hb : α<1) {N : ℕ} {g : Grid N}
    (R : Reference α g) (G : ℝ→ℝ)
    (hG : ∀ i ≤ N, ∃ s b : ℝ, ∀ X∈Set.Icc (g.v i) (g.v (i+1)), G X=s*X+b) :
    ∃ s b : ℕ→ℝ, Nonempty (Prefix R G s b N) := by
  classical
  let s : ℕ→ℝ := fun i => if hi : i≤N then Classical.choose (hG i hi) else 0
  let b : ℕ→ℝ := fun i => if hi : i≤N then Classical.choose (Classical.choose_spec (hG i hi)) else 0
  have hG' : ∀ i ≤ N, ∀ X∈Set.Icc (g.v i) (g.v (i+1)), G X=s i*X+b i := by
    intro i hi
    simp only [s,b,dif_pos hi]
    exact Classical.choose_spec (Classical.choose_spec (hG i hi))
  have hp : ∀ k ≤ N, Nonempty (Prefix R G s b k) := by
    intro k hk
    induction k with
    | zero => exact Prefix.zero R G s b hG'
    | succ k ih =>
      obtain ⟨P⟩ := ih (by omega)
      exact Prefix.advance ha hb R G s b hG' (by omega) P
  exact ⟨s,b,hp N le_rfl⟩

/-- The actual recorded geometric word supplies the generic reference.
No new geometric premise is inserted. -/
def recordedReference {α η P : ℝ} (hP : 0<P) {C : ℕ→ℝ} {m : ℕ}
    {S : RowLoader α η P C m} (R : Recorded S.tail)
    (hTimes : R.steps.map Bend.time=bendTimes P m) :
    Reference α (physicalGrid P hP m) where
  A := R.init
  bs := R.steps
  length := R.length_of_times hTimes
  area := R.init_area
  cuts k hk := by
    obtain ⟨_,hd,hpast,hray⟩ := R.cuts k hk
    exact ⟨R.cut_of_times hTimes k hk,hd,hpast,hray⟩

theorem recorded_reference_eval {α η P : ℝ} (hP : 0<P) {C : ℕ→ℝ} {m : ℕ}
    {S : RowLoader α η P C m} (R : Recorded S.tail)
    (hTimes : R.steps.map Bend.time=bendTimes P m) (z : Point) :
    planEval α (recordedReference hP R hTimes).A (recordedReference hP R hTimes).bs z=S.tail.net.F z :=
  R.eval z

theorem recorded_prefix_exists {α η P : ℝ} (ha : 0<α) (hb : α<1) (hP : 0<P)
    {C : ℕ→ℝ} {m : ℕ} {S : RowLoader α η P C m} (R : Recorded S.tail)
    (hTimes : R.steps.map Bend.time=bendTimes P m) (G : ℝ→ℝ)
    (hrow : ∀ i ≤ m, ∃ s b : ℝ, ∀ X∈Set.Icc (startX P i) (startX P i+P), G X=s*X+b)
    (hgap : ∀ i < m, ∃ s b : ℝ, ∀ X∈Set.Icc (startX P i+P) (startX P (i+1)), G X=s*X+b) :
    ∃ s b : ℕ→ℝ, Nonempty (Prefix (recordedReference hP R hTimes) G s b (3*m)) :=
  matched_prefix_exists ha hb (recordedReference hP R hTimes) G (physicalGrid_affine hP m G hrow hgap)

end CW2.Matched
