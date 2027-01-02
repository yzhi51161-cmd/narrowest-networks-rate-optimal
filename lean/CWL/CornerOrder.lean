import CWL.CarrierSlice
import CWL.CarrierMerge

/-! Stable orientation and comparison of two physical run endpoints on the
chosen Cartesian pivot of a recent-reset carrier. All points are rebuilt
from original polynomial lines and fixed endpoints, not recursively trimmed
coordinates. Nonzero homogeneous denominators are explicit. -/
noncomputable section
namespace CWL.Geometry
open CWL MvPolynomial

def physicalCorner {L : ℕ} (w : Coord 2 L → ℝ) (d : ℕ) (q : CornerID (2*d+1)) :=
  cornerValue (globalWire L d) (globalEnds (endpointMask w) d) q

theorem corner_history_order {L : ℕ} {a b : Coord 2 L → ℝ}
    (eq : historyCode a = historyCode b) (d : Fin (L+1)) (q q' : CornerID (2*d.val+1))
    (j : Fin 2) (hq : eval a (physicalCorner a d.val q).den ≠ 0)
    (hq' : eval a (physicalCorner a d.val q').den ≠ 0) :
    ((physicalCorner a d.val q).value a j < (physicalCorner a d.val q').value a j ↔
      (physicalCorner b d.val q).value b j < (physicalCorner b d.val q').value b j) ∧
    ((physicalCorner a d.val q).value a j = (physicalCorner a d.val q').value a j ↔
      (physicalCorner b d.val q).value b j = (physicalCorner b d.val q').value b j) := by
  have e : endpointMask a=endpointMask b := congrArg Prod.fst eq
  have H := stage_order (history_stage_agree eq d) (.inl (asSeed q)) (.inl (asSeed q')) j
  simp only [historyPoint,seedAt_asSeed] at H
  dsimp only [physicalCorner] at hq hq' ⊢
  rw [←e]
  exact H hq hq'

theorem label_corner_order {L : ℕ} {a b : Coord 2 L → ℝ}
    (eq : historyCode a = historyCode b) (s r : ℕ) (hd : s+r≤L)
    (q q' : CornerID (2*(s+r)+1)) (g : Fin r × Fin 2)
    (hq : eval a (physicalCorner a (s+r) q).den ≠ 0)
    (hq' : eval a (physicalCorner a (s+r) q').den ≠ 0) :
    let pos (w : Coord 2 L → ℝ) (p : CornerID (2*(s+r)+1)) :=
      (physicalCorner w (s+r) p).value w (pivot (blockWire w s r g))
    (pos a q < pos a q' ↔ pos b q < pos b q') ∧ (pos a q = pos a q' ↔ pos b q = pos b q') := by
  dsimp only
  rw [←history_pivot eq s r hd g]
  exact corner_history_order eq ⟨s+r,by omega⟩ q q' _ hq hq'

#print axioms label_corner_order
end CWL.Geometry
