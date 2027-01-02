import CWL.ActualTrace
import CWL.CanonicalArcCore

/-! Unconditional bad-interval existence for the actual network recurrence.
The trace family is a single choice for each parameter array with distinct
endpoint outputs. The geometry bound is a proved theorem. -/
noncomputable section
namespace CWL
open CW4 Set

theorem physical_coalescence : CoalescePhysical := by
  intro z K n ls C hn hneq hcov
  exact canonical_coalescence ls C hn hneq hcov

theorem actual_physical_trace {L : ℕ} (w : Coord 2 L → ℝ) (hends : DistinctEnds w) :
    Nonempty (PhysicalTrace w L) :=
  physical_trace_of_coalescence physical_coalescence w hends

theorem actual_trace_family {L : ℕ} (w : Coord 2 L → ℝ) (hends : DistinctEnds w) :
    Nonempty (TraceFamily (weights w) L 100) := by
  obtain ⟨F⟩ := actual_physical_trace w hends
  exact ⟨F.family⟩

def chosenPhysicalTrace (L : ℕ) (w : Coord 2 L → ℝ) (hends : DistinctEnds w) :
    PhysicalTrace w L := Classical.choice (actual_physical_trace w hends)

def chosenTraceFamily (L : ℕ) (w : Coord 2 L → ℝ) (hends : DistinctEnds w) :
    TraceFamily (weights w) L 100 := (chosenPhysicalTrace L w hends).family

/-- A fixed actual family supplies the genuine bad-interval bound. This
predicate does NOT yet assert deterministic polynomial replay: any final
BlockCount proof must link the chosen family to a verified chronological
execution history. -/
def actualGood : (L : ℕ) → (Coord 2 L → ℝ) → ℝ → ℝ → Prop :=
  gatedGood 100 chosenTraceFamily

theorem actual_good_badIntervals (L : ℕ) (ε : ℝ) (w : Coord 2 L → ℝ)
    (hL : 0 < L) (hε : 0 < ε) (he : ε < 1/16)
    (hf : ∀ x ∈ seg, ∀ y ∈ seg, x ≤ y → scalarTwo w x = scalarTwo w y → y-x ≤ 16*ε) :
    ∃ (J : ℕ) (a b : Fin J → ℝ),
      J ≤ 1600*L^3 ∧ (∀ j, a j ≤ b j) ∧
      (∑ j : Fin J, (b j-a j)) ≤ (1600:ℝ)*(L:ℝ)^3*ε ∧
      ∀ x ∈ seg, (∀ j, x ∉ Icc (a j) (b j)) → actualGood L w ε x :=
  gatedGood_badIntervals 100 chosenTraceFamily L ε w hL hε he hf

theorem actual_good_avoids {L : ℕ} {w : Coord 2 L → ℝ} {ε x : ℝ}
    (h : actualGood L w ε x) (j : ℕ) (hj : j < L) :
    layerState (weights w) (j+1) x ∉ geometricExceptions w j := by
  obtain ⟨hend,hg⟩ := h
  exact (chosenPhysicalTrace L w hend).avoids j hj x hg

#print axioms actual_physical_trace
#print axioms actual_trace_family
#print axioms actual_good_badIntervals
end CWL
