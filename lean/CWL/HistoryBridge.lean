import CWL.HistoryBudget
import CWL.HistoryRelations

/-! The global history code supplies exactly the same layer-local truth
tables for two networks and valid true endpoint witnesses. -/
noncomputable section
namespace CWL.Geometry
open MvPolynomial

theorem history_endpoint_value {L : ℕ} (w : CWL.Coord 2 L → ℝ) (d : ℕ) (hd : d≤L) (i : Fin 2) :
    (globalEnds (endpointMask w) d i).value w =
      CWL.run 0 (CWL.weights w) (CWL.inputTwo (i.val:ℝ)) d := by
  funext j
  have h := congrFun (CWL.follow_real 0 (by norm_num) w (CWL.inputTwo (i.val:ℝ)) d hd) j
  simpa [globalEnds, HomPoint.value, endpointMask] using h

theorem history_stage_agree {L : ℕ} {u v : CWL.Coord 2 L → ℝ}
    (h : historyCode u = historyCode v) (d : Fin (L+1))
    (k : StageQuery (2*d.val+1) (2*d.val+3)) :
    let E := endpointMask u
    let old := globalWire L d.val
    let new := fun i : Fin (2*d.val+3) => globalWire L (d.val+1) (Fin.cast (by omega) i)
    let rows := globalRows L d.val
    let ends := globalEnds E d.val
    Agree (eval u (stagePoly old new rows ends k)) (eval v (stagePoly old new rows ends k)) := by
  exact history_same_signs h ⟨d,k⟩

#print axioms history_endpoint_value
#print axioms history_stage_agree
end CWL.Geometry
