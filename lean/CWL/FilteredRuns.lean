import CWL.TaggedRuns
import Mathlib.Data.List.Nodup

/-! The positions of nonconstant raw records in the actual chronological
trace. A consecutive interval in the filtered positive list has a genuine
contiguous raw preimage; all suppressed constant records between the
moving ones are restored to the original domain of that run. -/
noncomputable section
open Set CW4 CWL.Geometry
namespace CWL

/-- Strictly increasing exact embedding of the filtered list into the raw
list. The original raw records are source-unique, so every true position
is in its range, not merely every distinct value. -/
structure FilterPositions {α : Type} (p : α→Bool) (xs : List α) where
  index : Fin (xs.filter p).length → Fin xs.length
  mono : StrictMono index
  matchGet : ∀ i, xs.get (index i) = (xs.filter p).get i
  allTrue : ∀ j, p (xs.get j) = true → ∃ i, index i = j

theorem filterPositions_exist {α : Type} (p : α→Bool) (xs : List α) (hn : xs.Nodup) :
    Nonempty (FilterPositions p xs) := by
  classical
  obtain ⟨is,his,hord⟩ := List.sublist_eq_map_getElem (List.filter_sublist (p:=p) (l:=xs))
  have hl : (xs.filter p).length = is.length := by
    have h := congrArg List.length his
    simpa using h
  let ix (i : Fin (xs.filter p).length) : Fin xs.length := is.get (Fin.cast hl i)
  have hm : ∀ i, xs.get (ix i) = (xs.filter p).get i := by
    intro i
    have hi : i.val < is.length := by rw [←hl]; exact i.isLt
    have h := congrArg (fun l => l[i.val]?) his
    simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem hi,
      Option.map_some, Option.some.injEq] at h
    exact h.symm
  refine ⟨⟨ix,?_,hm,?_⟩⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.mp hord i.val j.val
      (by rw [←hl]; exact i.isLt) (by rw [←hl]; exact j.isLt) hij
  · intro j hj
    have hm' : xs.get j ∈ xs.filter p := List.mem_filter.mpr ⟨List.get_mem ..,hj⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm'
    have h := List.nodup_iff_injective_getElem.mp hn
    refine ⟨i,h ?_⟩
    exact (hm i).trans hi

def chronologicalFilterPositions {n : ℕ} {ps : List Piece}
    (h : Chronological n ps) (p : Piece→Bool) : FilterPositions p ps :=
  Classical.choice (filterPositions_exist p ps (List.Nodup.of_map Piece.source h.id_invariant.1))

/-- The geometric moving view and the physical nonconstant-record filter
use exactly the same indices, with the same primitive source IDs. -/
theorem positive_view_eq (z : ℝ→V 2) (ps : List Piece) :
    ((ps.map (fun p => (p.source, (⟨z p.lo,z p.hi-z p.lo⟩ : Wire 2)))).filter
      (fun p => decide (p.2.dir ≠ 0))) =
    (ps.filter (fun p => decide (z p.lo≠z p.hi))).map
      (fun p => (p.source, (⟨z p.lo,z p.hi-z p.lo⟩ : Wire 2))) := by
  classical
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.filter_cons, ih]
    by_cases h : z p.lo=z p.hi
    · simp [h]
    · have he : z p.hi-z p.lo≠0 := sub_ne_zero.mpr (Ne.symm h)
      simp [he,h]

def intervalRecords {α : Type} (xs : List α) (i j : Fin xs.length) : List α :=
  (xs.drop i.val).take (j.val+1-i.val)

theorem intervalRecords_len {α : Type} (xs : List α) {i j : Fin xs.length} (h : i≤j) :
    (intervalRecords xs i j).length = j.val+1-i.val := by
  have h' : j.val+1-i.val ≤ xs.length-i.val := by have := j.isLt; omega
  simp [intervalRecords,List.length_take,List.length_drop,Nat.min_eq_left h']

theorem intervalRecords_ne {α : Type} (xs : List α) {i j : Fin xs.length} (h : i≤j) :
    intervalRecords xs i j ≠ [] :=
  List.length_pos_iff.mp (by rw [intervalRecords_len xs h]; exact Nat.sub_pos_of_lt (Nat.lt_succ_of_le h))

theorem intervalRecords_split {α : Type} (xs : List α) {i j : Fin xs.length} (h : i≤j) :
    xs = xs.take i.val ++ intervalRecords xs i j ++ xs.drop (j.val+1) := by
  have he : i.val+(j.val+1-i.val)=j.val+1 := by omega
  unfold intervalRecords
  rw [←List.take_add,he,List.take_append_drop]

theorem intervalRecords_head {α : Type} (xs : List α) {i j : Fin xs.length} (h : i≤j) :
    (intervalRecords xs i j).head (intervalRecords_ne xs h) = xs.get i := by
  rw [List.head_eq_getElem]
  simp [intervalRecords,List.get_eq_getElem]

theorem intervalRecords_last {α : Type} (xs : List α) {i j : Fin xs.length} (h : i≤j) :
    (intervalRecords xs i j).getLast (intervalRecords_ne xs h) = xs.get j := by
  rw [List.getLast_eq_getElem]
  have hl := intervalRecords_len xs h
  simp only [intervalRecords,List.getElem_take,List.getElem_drop,List.get_eq_getElem] at *
  congr 1
  omega

theorem intervalRecords_mem_iff {α : Type} (xs : List α) {i j : Fin xs.length}
    (h : i≤j) (x : α) :
    x∈intervalRecords xs i j ↔ ∃ k : Fin xs.length, i≤k ∧ k≤j ∧ xs.get k=x := by
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hx
    have hk' : k.val < j.val+1-i.val := by rw [←intervalRecords_len xs h]; exact k.isLt
    let t : Fin xs.length := ⟨i.val+k.val,by have := j.isLt; omega⟩
    refine ⟨t,?_,?_,?_⟩
    · change i.val ≤ i.val+k.val; omega
    · change i.val+k.val ≤ j.val
      have hh : i.val ≤ j.val := h
      omega
    · simpa [intervalRecords,List.get_eq_getElem,t] using hk
  · rintro ⟨k,hik,hkj,hx⟩
    have hki : k.val-i.val < (intervalRecords xs i j).length := by rw [intervalRecords_len xs h]; omega
    refine List.mem_iff_get.mpr ⟨⟨k.val-i.val,hki⟩,?_⟩
    have he : i.val+(k.val-i.val)=k.val := by omega
    simpa [intervalRecords,List.get_eq_getElem,he] using hx

theorem TaggedTrace.moving_carrier_cover {z : ℝ→V 2} {orig : ℕ→Set ℝ}
    {a b : ℝ} {K : Set ℝ} {ps : List Piece} (T : TaggedTrace z orig a b K ps)
    (e : Wire 2) (start : z a ∈ range e.atParam)
    (moving : ∀ p ∈ ps, z p.lo ≠ z p.hi → z p.lo ∈ range e.atParam ∧ z p.hi ∈ range e.atParam) :
    ∀ x ∈ K, z x ∈ range e.atParam := by
  induction T with
  | @single a b P id hdom =>
    have hstop : z b ∈ range e.atParam := by
      by_cases h : z a = z b
      · simpa [←h] using start
      · exact (moving (P.record id) (List.mem_singleton_self _) h).2
    exact P.carrier_from_ends e start hstop
  | @cons a b c d K ps P id hdom hbc hg Tail ih =>
    have hstop : z b ∈ range e.atParam := by
      by_cases h : z a = z b
      · simpa [←h] using start
      · exact (moving (P.record id) List.mem_cons_self h).2
    have pcover := P.carrier_from_ends e start hstop
    have qcover := ih (hg ▸ hstop) (fun p hp h => moving p (List.mem_cons_of_mem _ hp) h)
    intro x hx
    exact hx.elim (pcover x) (qcover x)

theorem GeoPiece.change_endpoints {z : ℝ→V 2} {a b c d : ℝ}
    (R : GeoPiece z a b) (ha : a=c) (hb : b=d) :
    ∃ S : GeoPiece z c d, S.domain=R.domain := by
  subst c; subst d; exact ⟨R,rfl⟩

/-- One actual maximal straight run of the filtered nonconstant raw stack,
bridging the constant records between its first/last moving records. -/
theorem TaggedTrace.filtered_run_piece {z : ℝ→V 2} {orig : ℕ→Set ℝ}
    {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) (hn : NoReturn z K)
    (P : FilterPositions (fun p => decide (z p.lo≠z p.hi)) ps)
    (i j : Fin (ps.filter (fun p => decide (z p.lo≠z p.hi))).length)
    (hij : i≤j) (e : Wire 2)
    (onLine : ∀ k, i≤k → k≤j →
      z ((ps.filter (fun p => decide (z p.lo≠z p.hi))).get k).lo ∈ range e.atParam ∧
      z ((ps.filter (fun p => decide (z p.lo≠z p.hi))).get k).hi ∈ range e.atParam) :
    ∃ R : GeoPiece z (ps.get (P.index i)).lo (ps.get (P.index j)).hi,
      R.domain = recordUnion orig (intervalRecords ps (P.index i) (P.index j)) ∧
      R.domain⊆K ∧ ∀ k, i≤k → k≤j →
        orig (ps.get (P.index k)).source ∩ Icc (ps.get (P.index k)).lo (ps.get (P.index k)).hi ⊆ R.domain := by
  let m := intervalRecords ps (P.index i) (P.index j)
  have hmord : P.index i≤P.index j := P.mono.monotone hij
  have hm : m≠[] := intervalRecords_ne ps hmord
  obtain ⟨F,S,hF⟩ := T.subtrace (ps.take (P.index i).val) m (ps.drop ((P.index j).val+1))
    hm (intervalRecords_split ps hmord)
  have start : z (m.head hm).lo ∈ range e.atParam := by
    rw [intervalRecords_head ps hmord,P.matchGet]; exact (onLine i le_rfl hij).1
  have moving : ∀ p ∈ m, z p.lo≠z p.hi → z p.lo∈range e.atParam ∧ z p.hi∈range e.atParam := by
    intro p hp hne
    obtain ⟨l,hl₁,hl₂,hl⟩ := (intervalRecords_mem_iff ps hmord p).mp hp
    obtain ⟨k,hk⟩ := P.allTrue l (by rw [hl]; simp [hne])
    have hi : i≤k := by
      by_contra! h
      exact (not_lt_of_ge hl₁) (hk ▸ P.mono h)
    have hj : k≤j := by
      by_contra! h
      exact (not_lt_of_ge hl₂) (hk ▸ P.mono h)
    have hp' : (ps.filter (fun p => decide (z p.lo≠z p.hi))).get k=p := by
      rw [←P.matchGet,hk,hl]
    simpa only [hp'] using onLine k hi hj
  have cover := S.moving_carrier_cover e start moving
  obtain ⟨Q,hQ⟩ := S.chain.merge_same_carrier (noReturn_mono hn hF) e cover
  have headEq := intervalRecords_head ps hmord
  have tailEq := intervalRecords_last ps hmord
  have he : (m.head hm).lo=(ps.get (P.index i)).lo := congrArg Piece.lo headEq
  have ht : (m.getLast hm).hi=(ps.get (P.index j)).hi := congrArg Piece.hi tailEq
  obtain ⟨R,hdom⟩ := Q.change_endpoints he ht
  have hR : R.domain=recordUnion orig m := hdom.trans (hQ.trans S.record_domain)
  refine ⟨R,hR,?_,?_⟩
  · rw [hdom,hQ]; exact hF
  · intro k hki hkj x hx
    rw [hR]
    have hp : ps.get (P.index k)∈m := (intervalRecords_mem_iff ps hmord _).mpr
      ⟨P.index k,P.mono.monotone hki,P.mono.monotone hkj,rfl⟩
    exact mem_iUnion₂.mpr ⟨_,hp,hx⟩

/-- Distinct increasing filtered intervals inherit disjoint chronological
original-input spans of their actual merged GeoPieces. -/
theorem TaggedTrace.filtered_runs_order {z : ℝ→V 2} {orig : ℕ→Set ℝ}
    {a b : ℝ} {K : Set ℝ} {ps : List Piece} (T : TaggedTrace z orig a b K ps)
    (P : FilterPositions (fun p => decide (z p.lo≠z p.hi)) ps)
    {q h : Fin (ps.filter (fun p => decide (z p.lo≠z p.hi))).length} (ord : q<h) :
    (ps.get (P.index q)).hi ≤ (ps.get (P.index h)).lo :=
  List.pairwise_iff_getElem.mp T.run_record_order _ _ (P.index q).isLt (P.index h).isLt (P.mono ord)

#print axioms filterPositions_exist
#print axioms TaggedTrace.filtered_run_piece
#print axioms TaggedTrace.filtered_runs_order
end CWL
