import CWL.FilteredRuns

/-! A numerical tagged-stack equality is enough to match every retained
positive tag to its true original-input record, with no uncharged
choice of raw source or endpoint. -/
noncomputable section
open Set CW4 CWL.Geometry
namespace CWL

def positiveRecords (z : ℝ→V 2) (ps : List Piece) :=
  ps.filter (fun p => decide (z p.lo≠z p.hi))

def sourceWire (z : ℝ→V 2) (slot : ℕ→ℕ) (p : Piece) : ℕ × Wire 2 :=
  (slot p.source, ⟨z p.lo,z p.hi-z p.lo⟩)

structure TagAlignment {α : Type} (z : ℝ→V 2) (ps : List Piece) (tags : List α)
    (slot : ℕ→ℕ) (lab : α→ℕ) (seg : α→Wire 2) where
  positions : FilterPositions (fun p => decide (z p.lo≠z p.hi)) ps
  len : tags.length = (positiveRecords z ps).length
  getMatch : ∀ i : Fin tags.length,
    (lab (tags.get i),seg (tags.get i)) =
      sourceWire z slot (ps.get (positions.index (Fin.cast len i)))

/-- Relabeling chronological source ordinals by semantic primitive IDs need
not be injective. Filtering the zero geometric segments is independent
of these labels. -/
theorem semantic_positive_view_eq (z : ℝ→V 2) (slot : ℕ→ℕ) (ps : List Piece) :
    ((ps.map (sourceWire z slot)).filter (fun p => decide (p.2.dir≠0))) =
      (positiveRecords z ps).map (sourceWire z slot) := by
  classical
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [positiveRecords,List.map_cons,List.filter_cons] at *
    by_cases h : z p.lo=z p.hi
    · simp [sourceWire,h]
      simpa using ih
    · have he : z p.hi-z p.lo≠0 := sub_ne_zero.mpr (Ne.symm h)
      simp [sourceWire,he,h]
      simpa using ih

theorem relabel_moving_view (z : ℝ→V 2) (slot : ℕ→ℕ) (ps : List Piece) :
    (((ps.map (sourceWire z id)).filter (fun p => decide (p.2.dir≠0))).map
      (fun p => (slot p.1,p.2))) =
      (ps.map (sourceWire z slot)).filter (fun p => decide (p.2.dir≠0)) := by
  rw [semantic_positive_view_eq z id ps,semantic_positive_view_eq z slot ps,List.map_map]
  rfl

/-- This equality is what actual labeled numerical replay provides. -/
theorem TagAlignment.of_mapped {α : Type} (z : ℝ→V 2) (ps : List Piece)
    (tags : List α) (slot : ℕ→ℕ) (lab : α→ℕ) (seg : α→Wire 2) (hn : ps.Nodup)
    (h : tags.map (fun t => (lab t,seg t))=(positiveRecords z ps).map (sourceWire z slot)) :
    Nonempty (TagAlignment z ps tags slot lab seg) := by
  obtain ⟨P⟩ := filterPositions_exist (fun p => decide (z p.lo≠z p.hi)) ps hn
  have hlen : tags.length=(positiveRecords z ps).length := by
    simpa using congrArg List.length h
  refine ⟨⟨P,hlen,?_⟩⟩
  intro i
  have hi : i.val < (positiveRecords z ps).length := by rw [←hlen]; exact i.isLt
  have hm := congrArg (fun l => l[i.val]?) h
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem hi,
    Option.map_some,Option.some.injEq] at hm
  rw [P.matchGet]
  exact hm

theorem TagAlignment.of_moving {α : Type} (z : ℝ→V 2) (ps : List Piece)
    (tags : List α) (slot : ℕ→ℕ) (lab : α→ℕ) (seg : α→Wire 2) {n : ℕ} (hn : Chronological n ps)
    (h : tags.map (fun t => (lab t,seg t))=
      ((ps.map (sourceWire z slot)).filter (fun p => decide (p.2.dir≠0)))) :
    Nonempty (TagAlignment z ps tags slot lab seg) := by
  apply TagAlignment.of_mapped z ps tags slot lab seg (List.Nodup.of_map Piece.source hn.id_invariant.1)
  rw [h]
  exact semantic_positive_view_eq z slot ps

namespace TagAlignment
variable {α : Type} {z : ℝ→V 2} {ps : List Piece} {tags : List α}
variable {slot : ℕ→ℕ} {lab : α→ℕ} {seg : α→Wire 2} (A : TagAlignment z ps tags slot lab seg)

def rawIndex (i : Fin tags.length) : Fin ps.length := A.positions.index (Fin.cast A.len i)
def physicalRecord (i : Fin tags.length) : Piece := ps.get (A.rawIndex i)

theorem rawIndex_mono : StrictMono A.rawIndex := fun _ _ h => A.positions.mono h

theorem physical_source (i : Fin tags.length) : lab (tags.get i) = slot (A.physicalRecord i).source :=
  congrArg Prod.fst (A.getMatch i)

theorem physical_first (i : Fin tags.length) : z (A.physicalRecord i).lo = (seg (tags.get i)).atParam 0 := by
  have hh : seg (tags.get i) = (sourceWire z slot (A.physicalRecord i)).2 := congrArg Prod.snd (A.getMatch i)
  rw [hh]
  simp [sourceWire,Wire.atParam]

theorem physical_last (i : Fin tags.length) : z (A.physicalRecord i).hi = (seg (tags.get i)).atParam 1 := by
  have hh : seg (tags.get i) = (sourceWire z slot (A.physicalRecord i)).2 := congrArg Prod.snd (A.getMatch i)
  rw [hh]
  simp [sourceWire,Wire.atParam,sub_add_cancel]

theorem physical_positive (i : Fin tags.length) : z (A.physicalRecord i).lo ≠ z (A.physicalRecord i).hi := by
  have hi : (positiveRecords z ps).get (Fin.cast A.len i) ∈ positiveRecords z ps := List.get_mem ..
  have ht := (List.mem_filter.mp hi).2
  have hh : A.physicalRecord i=(positiveRecords z ps).get (Fin.cast A.len i) := A.positions.matchGet _
  rw [hh]
  exact decide_eq_true_eq.mp ht

/-- A physically observed surviving source ordinal has exactly the
record denoted by its tag, not a different visit on the same line. -/
theorem raw_record_eq_of_source {n : ℕ} (hn : Chronological n ps)
    (inj : Function.Injective slot) (j : Fin ps.length) (i : Fin tags.length)
    (h : slot (ps.get j).source = lab (tags.get i)) :
    j = A.rawIndex i := by
  have hin := List.nodup_iff_injective_getElem.mp hn.id_invariant.1
  let j' : Fin (ps.map Piece.source).length := ⟨j.val,by simpa using j.isLt⟩
  let i' : Fin (ps.map Piece.source).length := ⟨(A.rawIndex i).val,by simpa using (A.rawIndex i).isLt⟩
  have hh : j'=i' := hin (by
    have he := inj (h.trans (A.physical_source i))
    simpa [j',i',List.getElem_map,List.get_eq_getElem,physicalRecord] using he)
  exact Fin.ext (congrArg (fun x : Fin (ps.map Piece.source).length => x.val) hh)

/-- Extract the real maximal-run body for any consecutive tag interval
on a shared carrier. The returned domain includes all input domains of
all tags in that interval, and nothing outside the corresponding raw slice. -/
theorem tag_run_piece {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ}
    (T : TaggedTrace z orig a b K ps) (hn : NoReturn z K)
    (i j : Fin tags.length) (hij : i≤j) (line : Wire 2)
    (cover : ∀ k, i≤k → k≤j →
      (seg (tags.get k)).atParam 0 ∈ range line.atParam ∧
      (seg (tags.get k)).atParam 1 ∈ range line.atParam) :
    ∃ R : GeoPiece z (A.physicalRecord i).lo (A.physicalRecord j).hi,
      R.domain = recordUnion orig (intervalRecords ps (A.rawIndex i) (A.rawIndex j)) ∧
      R.domain⊆K ∧ ∀ k, i≤k → k≤j →
        orig (A.physicalRecord k).source ∩ Icc (A.physicalRecord k).lo (A.physicalRecord k).hi ⊆ R.domain := by
  let i' := Fin.cast A.len i
  let j' := Fin.cast A.len j
  have h' : i'≤j' := hij
  have hcover : ∀ (k : Fin (positiveRecords z ps).length), i'≤k → k≤j' →
      z ((positiveRecords z ps).get k).lo ∈ range line.atParam ∧
      z ((positiveRecords z ps).get k).hi ∈ range line.atParam := by
    intro k hk₁ hk₂
    let t := Fin.cast A.len.symm k
    have ht : i≤t := hk₁
    have ht' : t≤j := hk₂
    have hx : (A.physicalRecord t)=(positiveRecords z ps).get k := by
      have he : Fin.cast A.len t=k := Fin.ext rfl
      change ps.get (A.positions.index (Fin.cast A.len t))=_
      rw [he,A.positions.matchGet]
      rfl
    simpa only [←A.physical_first t,←A.physical_last t,hx] using cover t ht ht'
  obtain ⟨R,hR,hK,hM⟩ := T.filtered_run_piece hn A.positions i' j' h' line hcover
  exact ⟨R,hR,hK,fun k hk₁ hk₂ => hM (Fin.cast A.len k) hk₁ hk₂⟩

/-- A run containing a nonconstant first primitive cannot collapse to a
point: no-return would force that first primitive's stop state to be the
run's initial state. -/
theorem tag_run_positive {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ}
    (T : TaggedTrace z orig a b K ps) (i j : Fin tags.length)
    (R : GeoPiece z (A.physicalRecord i).lo (A.physicalRecord j).hi)
    (includeFirst : orig (A.physicalRecord i).source ∩
        Icc (A.physicalRecord i).lo (A.physicalRecord i).hi ⊆ R.domain) :
    z (A.physicalRecord i).lo ≠ z (A.physicalRecord j).hi := by
  have hmem : A.physicalRecord i ∈ ps := List.get_mem ..
  obtain ⟨Q,hQ,_⟩ := T.run_record_geo _ hmem
  have htail : (A.physicalRecord i).hi ∈ R.domain := includeFirst (hQ ▸ Q.last)
  intro he
  have hh := R.simple R.first R.last htail (R.ordered htail).1 (R.ordered htail).2 he
  exact A.physical_positive i hh.symm

/-- Different maximal runs of the same retained stack have nonoverlapping
chronological original-input ranges. -/
theorem tag_runs_order {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ}
    (T : TaggedTrace z orig a b K ps) {j i : Fin tags.length} (h : j < i) :
    (A.physicalRecord j).hi ≤ (A.physicalRecord i).lo :=
  T.filtered_runs_order A.positions (show Fin.cast A.len j < Fin.cast A.len i from h)

end TagAlignment
#print axioms TagAlignment.of_mapped
#print axioms TagAlignment.tag_run_piece
#print axioms TagAlignment.tag_runs_order
end CWL
