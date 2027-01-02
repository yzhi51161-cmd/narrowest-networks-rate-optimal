import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! A chronological stack records each straight primitive image by the
portion of its original affine parameter interval still represented. Erasing
a suffix can crop one old entry, but can never duplicate its identity. -/
namespace CWL.Geometry

structure Piece where
  source : ℕ
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi

def Piece.crop (p : Piece) (c : ℝ) : Piece :=
  ⟨p.source,p.lo,max p.lo (min c p.hi),le_max_left _ _⟩

theorem Piece.crop_inside (p : Piece) (c : ℝ) :
    (p.crop c).lo = p.lo ∧ (p.crop c).hi ≤ p.hi := by
  exact ⟨rfl, max_le p.ordered (min_le_right ..)⟩

/-- Cropping at an existing vertex or at an interior point of one entry.
Either way the source-ID list is a prefix of the old one. -/
inductive Crop : List Piece → List Piece → Prop
  | vertex (pre post : List Piece) : Crop (pre++post) pre
  | edge (pre : List Piece) (p : Piece) (post : List Piece) (c : ℝ) :
      Crop (pre++p::post) (pre++[p.crop c])

theorem Crop.prefix {old kept : List Piece} (h : Crop old kept) :
    List.IsPrefix (kept.map Piece.source) (old.map Piece.source) := by
  cases h with
  | vertex pre post => exact ⟨post.map Piece.source, by simp⟩
  | edge pre p post c => exact ⟨post.map Piece.source, by simp [Piece.crop]⟩

/-- Step n pushes a fresh ID n (possibly after trimming its front), or no
record when the candidate has no retained nonconstant traversal. -/
inductive Chronological : ℕ → List Piece → Prop
  | nil : Chronological 0 []
  | push {n old kept} (prior : Chronological n old) (h : Crop old kept)
      (lo hi : ℝ) (yes : lo ≤ hi) :
      Chronological (n+1) (kept++[⟨n,lo,hi,yes⟩])
  | skip {n old kept} (prior : Chronological n old) (h : Crop old kept) :
      Chronological (n+1) kept

theorem Chronological.id_invariant {n ps} (h : Chronological n ps) :
    (ps.map Piece.source).Nodup ∧ (∀ i ∈ ps.map Piece.source, i < n) := by
  induction h with
  | nil => simp
  | @skip n old kept _ h ih =>
    obtain ⟨h₁,h₂⟩ := ih
    exact ⟨h.prefix.sublist.nodup h₁, fun i hi => Nat.lt_succ_of_lt (h₂ i (h.prefix.mem hi))⟩
  | @push n old kept _ h lo hi yes ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have hd := h.prefix.sublist.nodup h₁
    have hn : n ∉ kept.map Piece.source := fun hn => (Nat.lt_irrefl _) (h₂ n (h.prefix.mem hn))
    constructor
    · simp only [List.map_append,List.map_cons,List.map_nil]
      exact List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨hn,hd⟩)
    · intro i hmem
      simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact Nat.lt_succ_of_lt (h₂ i (h.prefix.mem hmem))
      · exact Nat.lt_succ_self _

theorem Chronological.unique_slot {n ps} (h : Chronological n ps) :
    Function.Injective (fun i : Fin ps.length => (ps[i.val]).source) := by
  intro i j he
  have hl : (ps.map Piece.source).length = ps.length := by simp
  let k := i.cast hl.symm
  let l := j.cast hl.symm
  have he' : (ps.map Piece.source)[k.val] = (ps.map Piece.source)[l.val] := by
    simpa [k,l] using he
  have hh : k = l := (List.nodup_iff_injective_getElem.mp h.id_invariant.1) he'
  exact Fin.ext (congrArg (fun z : Fin (ps.map Piece.source).length => z.val) hh)

/-- The retained interval behind a particular primitive has one post-merge
geometric edge label, for *any* assignment of such labels to the final list.
Thus later pops cannot send two survivors of that primitive to different edges. -/
theorem Chronological.owner_unique {n ps} (h : Chronological n ps)
    (edge : Fin ps.length → ℕ) {i j : Fin ps.length}
    (same_source : (ps[i.val]).source = (ps[j.val]).source) : edge i = edge j :=
  congrArg edge (h.unique_slot same_source)

#print axioms Chronological.owner_unique
end CWL.Geometry
