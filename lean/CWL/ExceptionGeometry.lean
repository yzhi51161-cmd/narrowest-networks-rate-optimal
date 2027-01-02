import CWL.ActualTrace

/-! Every needed finite exceptional point is contained in the exact event
set charged by the actual one-layer trace. -/
noncomputable section
namespace CWL
open CW4 Set Geometry

theorem exception_newBase {L : ℕ} {w : Coord 2 L → ℝ} {j : ℕ} {e : Wire 2}
    (he : e ∈ actualCarriers w (j+1)) :
    e.base ∈ geometricExceptions w j := by
  classical
  unfold geometricExceptions
  apply List.mem_toFinset.mpr
  simp only [List.mem_append,List.mem_cons,List.mem_nil_iff]
  exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem he)))

theorem exception_newTurn {L : ℕ} {w : Coord 2 L → ℝ} {j : ℕ} {v : Vec 2}
    (hv : IsTurnOf (actualCarriers w (j+1)) v) :
    v ∈ geometricExceptions w j := by
  classical
  unfold geometricExceptions
  apply List.mem_toFinset.mpr
  simp only [List.mem_append]
  exact Or.inl (Or.inr (turn_mem_candidates hv))

theorem exception_newCrossing {L : ℕ} {w : Coord 2 L → ℝ} {j : ℕ} {e f : Wire 2}
    (he : e ∈ actualCarriers w (j+1)) (hf : f ∈ actualCarriers w (j+1)) :
    crossPoint e f ∈ geometricExceptions w j := by
  classical
  unfold geometricExceptions
  apply List.mem_toFinset.mpr
  simp only [List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨e,he,List.mem_map_of_mem hf⟩))

theorem exception_endpoints {L : ℕ} (w : Coord 2 L → ℝ) (j : ℕ) :
    layerState (weights w) (j+1) 0 ∈ geometricExceptions w j ∧
    layerState (weights w) (j+1) 1 ∈ geometricExceptions w j := by
  classical
  constructor <;> unfold geometricExceptions <;> apply List.mem_toFinset.mpr <;> simp

theorem exception_oldTurn_image {L : ℕ} {w : Coord 2 L → ℝ} {j : ℕ} {x : ℝ}
    (hv : IsTurnOf (actualCarriers w j) (layerState (weights w) j x)) :
    layerState (weights w) (j+1) x ∈ geometricExceptions w j := by
  classical
  rw [layerState_succ]
  unfold geometricExceptions
  apply List.mem_toFinset.mpr
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _
    (turn_mem_candidates hv)))

/-- Affine gate value along a carrier is its base value plus its parameter
times its directional value. -/
theorem gate_wire_affine (W : ℕ → Row 2) (j : ℕ) (e : Wire 2) (i : Fin 2) (t : ℝ) :
    gateTwo (actualRows W j) (actualBias W j) (e.atParam t) i =
      gateTwo (actualRows W j) (actualBias W j) e.base i +
        t * gateTwo (actualRows W j) 0 e.dir i := by
  simp [gateTwo,Wire.atParam_coord]
  ring

theorem oldGatePoint_correct (W : ℕ → Row 2) (j : ℕ) (e : Wire 2) (i : Fin 2) {t : ℝ}
    (hs : gateTwo (actualRows W j) 0 e.dir i ≠ 0)
    (h0 : gateTwo (actualRows W j) (actualBias W j) (e.atParam t) i = 0) :
    oldGatePoint W j e i = e.atParam t := by
  rw [gate_wire_affine] at h0
  dsimp only [oldGatePoint]
  congr 1
  apply (div_eq_iff hs).mpr
  linarith

theorem exception_oldGate_image {L : ℕ} {w : Coord 2 L → ℝ} {j : ℕ} {x : ℝ}
    {e : Wire 2} (he : e ∈ actualCarriers w j) (i : Fin 2) {t : ℝ}
    (ht : layerState (weights w) j x = e.atParam t)
    (hs : gateTwo (actualRows (weights w) j) 0 e.dir i ≠ 0)
    (h0 : gateTwo (actualRows (weights w) j) (actualBias (weights w) j) (e.atParam t) i = 0) :
    layerState (weights w) (j+1) x ∈ geometricExceptions w j := by
  classical
  have hp : oldGatePoint (weights w) j e i ∈ oldGatePoints (weights w) j (actualCarriers w j) :=
    List.mem_flatMap.mpr ⟨e,he,List.mem_ofFn.mpr ⟨i,rfl⟩⟩
  have hp' := oldGatePoint_correct (weights w) j e i hs h0
  rw [layerState_succ]
  change reluTwo (actualRows (weights w) j) (actualBias (weights w) j)
    (layerState (weights w) j x) ∈ geometricExceptions w j
  rw [ht,←hp']
  unfold geometricExceptions
  apply List.mem_toFinset.mpr
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ hp))

#print axioms exception_oldGate_image
end CWL
