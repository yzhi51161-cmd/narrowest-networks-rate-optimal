import CWL.HistoryBridge
import CWL.SeedIncoming

/-! Connect the actual layer recurrence and next carrier indices to the
symbolic history tables: the first m carrier labels are propagated old
lines, and the last two labels are the coordinate axes. -/
noncomputable section
open CW4 MvPolynomial
namespace CWL.Geometry
variable {L : ℕ}

theorem global_wire_forward (L d : ℕ) (j : Fin (2*d+1)) :
    globalWire L (d+1) ⟨j.val,by omega⟩ = projectedStep d (globalWire L d j) := by
  have hj : j.val<((lineCatalog L d).map (projectedStep d)).length := by
    simpa only [List.length_map,lineCatalog_size] using j.isLt
  simp only [globalWire,List.get_eq_getElem,lineCatalog,List.getElem_append_left hj,
    List.getElem_map]

theorem global_wire_axis (L d : ℕ) (j : Fin 2) :
    globalWire L (d+1) ⟨(2*d+1)+j.val,by omega⟩ = polyAxis _ j := by
  have hj : ((lineCatalog L d).map (projectedStep d)).length ≤ (2*d+1)+j.val := by
    simp only [List.length_map,lineCatalog_size]; omega
  simp only [globalWire,List.get_eq_getElem,lineCatalog,List.getElem_append_right hj,List.getElem_ofFn,
    List.length_map,lineCatalog_size,Nat.add_sub_cancel_left]

theorem global_row_correct (w : Coord 2 L→ℝ) (d : ℕ) (x : Vec 2) (j) :
    (globalRows L d j).apply w x = affineStep (weights w d) x j := by
  simp [globalRows,PRow.apply,affineStep,weights,Fin.sum_univ_two,add_assoc]

theorem lineAt_real (w : σ→ℝ) (p : PWire σ) (r : ℝ) :
    lineAt w p r = (p.evaluate w).atParam r := by
  funext j
  simp [lineAt,Wire.atParam_coord,PWire.evaluate,add_comm]

def weightedRelu (w : Coord 2 L→ℝ) (d : ℕ) (x : Vec 2) : Vec 2 :=
  coordAct 0 (affineStep (weights w d) x)

theorem weighted_relu_endpoint (w : Coord 2 L→ℝ) (d : ℕ) (hd : d<L) (i : Fin 2) :
    weightedRelu w d ((globalEnds (endpointMask w) d i).value w) =
      (globalEnds (endpointMask w) (d+1) i).value w := by
  rw [history_endpoint_value w d (by omega),history_endpoint_value w (d+1) (by omega)]
  rfl

/-- The real network image of the whole old edge on a fixed mask lies on
the new carrier `seedCarrier` picked by the input program, even for singular
affine maps or two nonpositive rows. -/
theorem mask_image_on_global_wire (w : Coord 2 L→ℝ) (d : ℕ) (j : Fin (2*d+1))
    (mask : Fin 2→Bool) (z : Vec 2) (hz : ∃ r, ((globalWire L d j).evaluate w).atParam r=z) :
    let c := seedCarrier j mask
    let x := fun i => if mask i then (globalRows L d i).apply w z else 0
    ∃ v, ((globalWire L (d+1) c).evaluate w).atParam v=x := by
  dsimp only
  by_cases h₀ : mask 0 = true
  · by_cases h₁ : mask 1 = true
    · obtain ⟨r,hr⟩ := hz
      have eqc : seedCarrier j mask = ⟨j.val,by omega⟩ := by simp [seedCarrier,h₀,h₁]
      refine ⟨r,?_⟩; rw [eqc,global_wire_forward,projectedStep_eval,hr]
      funext s; fin_cases s <;> simp [h₀,h₁,global_row_correct]
    · have eqc : seedCarrier j mask = ⟨(2*d+1)+(0:Fin 2).val,by omega⟩ := by
        simp [seedCarrier,h₀,h₁]
      refine ⟨(globalRows L d 0).apply w z,?_⟩
      rw [eqc,global_wire_axis,polyAxis_eval]; funext s; fin_cases s <;> simp [h₀,h₁,axis]
  · have e : seedCarrier j mask = ⟨(2*d+1)+(1:Fin 2).val,by omega⟩ := by
      simp [seedCarrier,h₀]
    refine ⟨if mask 1 then (globalRows L d 1).apply w z else 0,?_⟩
    rw [e,global_wire_axis,polyAxis_eval]; funext s; fin_cases s <;> simp [h₀,axis]

#print axioms mask_image_on_global_wire
#print axioms weighted_relu_endpoint
end CWL.Geometry
