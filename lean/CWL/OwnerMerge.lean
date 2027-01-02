import CWL.Geometry
import CWL.Provenance

noncomputable section
namespace CWL.Geometry
open CW4

/-- Maximal collinear runs in the retained traversal. A zero determinant
starts no new geometric edge; an actual non-collinear turn starts exactly one. -/
def mergedIndex (d : ℕ → V 2) : ℕ → ℕ
  | 0 => 0
  | j+1 => mergedIndex d j + if cross (d j) (d (j+1)) = 0 then 0 else 1

theorem mergedIndex_eq_next (d : ℕ→V 2) (j : ℕ) :
    mergedIndex d (j+1) = mergedIndex d j ↔ cross (d j) (d (j+1)) = 0 := by
  by_cases h : cross (d j) (d (j+1)) = 0 <;> simp [mergedIndex,h]

theorem mergedIndex_mono (d : ℕ→V 2) : Monotone (mergedIndex d) :=
  monotone_nat_of_le_succ (by intro j; simp [mergedIndex])

/-- Read off a retained primitive's maximal-edge ID using only its source
and the final retained traversal. It is undefined if that source was popped. -/
def edgeBySource (ps : List Piece) (d : ℕ→V 2) (source : ℕ) : Option ℕ :=
  if h : ∃ i : Fin ps.length, (ps[i.val]).source = source then
    some (mergedIndex d (Classical.choose h).val) else none

theorem surviving_edge_id {n ps} (hp : Chronological n ps) (d : ℕ→V 2)
    (i : Fin ps.length) : edgeBySource ps d (ps[i.val]).source = some (mergedIndex d i.val) := by
  have hex : ∃ j : Fin ps.length, (ps[j.val]).source = (ps[i.val]).source := ⟨i,rfl⟩
  rw [edgeBySource,dif_pos hex,hp.unique_slot (Classical.choose_spec hex)]

#print axioms surviving_edge_id
end CWL.Geometry
