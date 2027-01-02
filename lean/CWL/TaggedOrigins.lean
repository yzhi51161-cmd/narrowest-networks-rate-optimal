import CWL.TaggedReplay
import Mathlib.Data.List.Nodup

/-! Raw-cell provenance for the concrete polygonal eraser. Trimming a piece
does not duplicate or change its originating cell. Hence each surviving cell
has a unique position, and a single deterministic outgoing maximal-edge ID. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n : ℕ}

private theorem keep_origins {P : SiteMap σ m n} {u} (e : TaggedEdge m n) :
    ((keepPositive P u e).map TaggedEdge.origin).Sublist [e.origin] := by
  classical
  unfold keepPositive; split <;> simp

theorem snap_origins {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {u}
    (xs : List (TaggedEdge m n)) (z : TaggedEdge m n) :
    ((snapPush old new rows ends u xs z).map TaggedEdge.origin).Sublist
       (xs.map TaggedEdge.origin ++ [z.origin]) := by
  dsimp only [snapPush]; split
  · rw [List.map_append]; exact (keep_origins z).append_left _
  · rename_i i c h
    rw [List.map_append,List.map_append]
    apply List.Sublist.append _ (keep_origins _)
    have hs := (List.take_sublist (i.val+1) xs).map TaggedEdge.origin
    rw [List.take_succ_eq_append_getElem i.isLt, List.map_append,List.map_singleton] at hs
    exact ((keep_origins _).append_left _).trans hs

theorem replay_origins {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {u}
    (input initial : List (TaggedEdge m n)) :
    ((input.foldl (snapPush old new rows ends u) initial).map TaggedEdge.origin).Sublist
      (initial.map TaggedEdge.origin ++ input.map TaggedEdge.origin) := by
  induction input generalizing initial with
  | nil => simp
  | cons e xs ih =>
    simp only [List.foldl_cons,List.map_cons]
    refine (ih _).trans ?_
    have h := (snap_origins (old:=old) (new:=new) (rows:=rows) (ends:=ends) (u:=u)
      initial e).append_right (xs.map TaggedEdge.origin)
    simpa only [List.append_assoc,List.singleton_append] using h

def tagOwner (st : List (TaggedEdge m n)) (group : ℕ→ℕ) (source : ℕ) : Option ℕ :=
  if h : ∃ i : Fin st.length, (st.get i).origin = source then
    some (group (Classical.choose h).val) else none

theorem owner_of_survivor {xs : List (TaggedEdge m n)}
    (h : (xs.map TaggedEdge.origin).Nodup) (group : ℕ→ℕ) (i : Fin xs.length) :
    tagOwner xs group (xs.get i).origin = some (group i.val) := by
  let s := (xs.get i).origin
  have hi : ∃ j : Fin xs.length, (xs.get j).origin=s := ⟨i,rfl⟩
  have hj := Classical.choose_spec hi
  have eq : Classical.choose hi = i := by
    have hin := List.nodup_iff_injective_getElem.mp h
    let j' : Fin (xs.map TaggedEdge.origin).length :=
      ⟨(Classical.choose hi).val, by simpa using (Classical.choose hi).isLt⟩
    let i' : Fin (xs.map TaggedEdge.origin).length := ⟨i.val,by simpa using i.isLt⟩
    have he : j' = i' := hin (a₁:=j') (a₂:=i')
      (by simpa only [j',i',List.getElem_map,List.get_eq_getElem,s] using hj)
    exact Fin.ext (congrArg (fun t : Fin (xs.map TaggedEdge.origin).length => t.val) he)
  change tagOwner xs group s=_
  rw [tagOwner,dif_pos hi,eq]

/-- This concerns the actual `snapPush` loop, not a supplied cut plan. -/
theorem replay_cell_owner {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {u}
    (input : List (TaggedEdge m n)) (hn : (input.map TaggedEdge.origin).Nodup)
    (group : ℕ→ℕ) :
    let st := input.foldl (snapPush old new rows ends u) []
    ∀ i : Fin st.length, tagOwner st group (st.get i).origin = some (group i.val) := by
  have h := (replay_origins (old:=old) (new:=new) (rows:=rows) (ends:=ends) (u:=u)
    input []).nodup (by simpa using hn)
  exact owner_of_survivor h group

#print axioms replay_origins
#print axioms replay_cell_owner
end CWL.Geometry
