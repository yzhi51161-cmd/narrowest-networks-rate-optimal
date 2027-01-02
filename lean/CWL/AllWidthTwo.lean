import CWL.RealizedStage
import CWL.PartitionComplete
import CWL.CoresProof

/-! AllWidthTwo -/



/-! Width two cannot attain the general fixed-width depth exponent. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4
theorem actual_spine_exists {L : ℕ} (w : Coord 2 L→ℝ) (sep : DistinctEnds w) :
    Nonempty (LiveSpine w) := by
  apply iterate_prefix (fun _ P=>SpinePayload P)
  · exact ⟨SpinePrefix.initial w,⟨SpinePayload.initial w⟩⟩
  · intro d hd P A
    obtain ⟨xs,hX,_,hall⟩ := partition_layer_inputs P A.partition sep hd
    let ms : MatchedInputs P := ⟨xs,hX,
      hall.imp (fun _ _ h=>⟨h.1,h.2.1⟩),hall.imp (fun _ _ h=>h.2.2)⟩
    obtain ⟨S⟩ := apply_matched_inputs hd sep P A ms
    obtain ⟨⟨C⟩,hc⟩ := positive_seed_cores sep hd S.trace (S.T.simple _ le_rfl)
      (visitOrigin 1 (inputProgram w d)) S.align (traceGood S.T.family) S.found
    exact extend_prefix_payload P sep hd S.T S.past S.good C S.count hc
  · exact fun d hd=>(actual_program_invariants w sep d hd.le).1

end CWL.Geometry

namespace CWL
/-- Worst-case uniform error against the unit C² ball for an affine-output
scalar ReLU network of width at most two and at most L hidden layers.
The exponent is -4+1/2; the only explicit external premise is the
real-polynomial sign-pattern theorem. -/
theorem relu_width_two (hw : WarrenBound) :
    ∃ c : ℝ, 0<c ∧ ∀ L : ℕ, 1≤L →
      ∃ f : ℝ → ℝ, CW4.UnitC2 f ∧ ∀ n : CW4.Net 0 1 1,
        CW4.BoundWidth 2 n → n.depth≤L →
          ∃ x ∈ CW4.seg, c/(L:ℝ)^((7:ℝ)/2) ≤ |BPack.scalar n x-f x| :=
  Geometry.lower_from_spines hw (fun _ w sep=>Classical.choice (Geometry.actual_spine_exists w sep))

#print axioms Geometry.actual_spine_exists
#print axioms relu_width_two
end CWL
