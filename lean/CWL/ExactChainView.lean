import CWL.PositiveChain

/-! The ordered view uses exactly the supplied geometric footprint list,
so a point-contact computation on that list can be replayed on the
underlying original-input domains. -/
noncomputable section
namespace CWL
open CW4 Set Geometry

theorem GeoTraceList.exactView {z : ℝ → V 2} {a b : ℝ} {K : Set ℝ} {ls : List (Wire 2)}
    (C : GeoTraceList z a b K ls) :
    ∃ U : OrderedSegmentView z K ls.length, ∀ i, U.segments i = ls.get i := by
  induction C with
  | single P =>
    refine ⟨{
      pieces := fun _ => P.domain
      segments := fun _ => GeometricSegment P
      source := fun _ => source_of_piece P
      inside := fun _ => Subset.rfl
      cover := fun x hx => ⟨⟨0,by simp⟩,hx⟩
      order := by
        intro i j h
        have hi : i.val < 1 := by simpa using i.isLt
        have hj : j.val < 1 := by simpa using j.isLt
        have hh : i.val < j.val := h
        omega
    },?_⟩
    intro i
    simp
  | @cons a b c d K ls P hbc hglue T ih =>
    obtain ⟨U,hU⟩ := ih
    let D : Fin (ls.length+1) → Set ℝ := Fin.cases P.domain U.pieces
    let E : Fin (ls.length+1) → Wire 2 := Fin.cases (GeometricSegment P) U.segments
    refine ⟨{
      pieces := D
      segments := E
      source := ?_
      inside := ?_
      cover := ?_
      order := ?_
    },?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact source_of_piece P
      · exact U.source i
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact subset_union_left
      · exact (U.inside i).trans subset_union_right
    · intro x hx
      rcases hx with hx|hx
      · let j : Fin (ls.length+1) := 0
        refine ⟨j,?_⟩
        simpa [j,D] using hx
      · obtain ⟨i,hi⟩ := U.cover x hx
        exact ⟨i.succ,hi⟩
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro h; exact False.elim ((lt_irrefl _) h)
        · intro hij x hx y hy
          exact (P.ordered hx).2.trans (hbc.trans (T.chain.ordered.1 (U.inside j' hy)).1)
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro h; exact False.elim ((not_lt_of_ge (Fin.zero_le _)) h)
        · intro hij
          exact U.order i' j' (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact hU j

/-- Geometric contact projection directly on the positive footprint list
of a true non-returning stack; no choice of support labels is supposed. -/
theorem first_positive_contact_matches {z : ℝ → V 2} {K D : Set ℝ} {a b : ℝ} {ls : List (Wire 2)}
    (C : GeoTraceList z a b K ls)
    (hn : NoReturn z K) (hne : z a ≠ z b)
    (new : Wire 2) (incoming : OrientedSource z D new)
    {c d : ℝ} (hc : EarliestLatest z K D c d)
    {i : Fin (keepNonconstant ls).length} {s t : ℝ}
    (hh : SegmentHit ((keepNonconstant ls).get i) new s t)
    (hfirst : Earliest ((keepNonconstant ls).get i) new s)
    (hindex : ∀ j u v, SegmentHit ((keepNonconstant ls).get j) new u v → i ≤ j) :
    z c = ((keepNonconstant ls).get i).atParam s ∧ z d = new.atParam t := by
  obtain ⟨U,hU⟩ := (C.suppress_constants hn hne).exactView
  have hh' : SegmentHit (U.segments i) new s t := by simpa only [hU] using hh
  have hfirst' : Earliest (U.segments i) new s := by simpa only [hU] using hfirst
  have hindex' : ∀ j u v, SegmentHit (U.segments j) new u v → i ≤ j :=
    fun j u v h => hindex j u v (by simpa only [hU] using h)
  exact ⟨(earliest_projection U new incoming hc hh' hfirst' hindex').trans (congrArg (fun e => e.atParam s) (hU i)),
    latest_projection U new incoming hc hh' hfirst' hindex'⟩

#print axioms GeoTraceList.exactView
#print axioms first_positive_contact_matches
end CWL
