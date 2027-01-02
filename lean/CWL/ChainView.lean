import CWL.ContactProjection

/-! Every true compact ordered affine chain has an indexed original-domain
view covering exactly its retained source. No occurrence is collapsed
merely because two lines coincide. -/
noncomputable section
namespace CWL
open CW4 Set Geometry

theorem GeoChain.toOrderedView {z : ℝ → V 2} {a b : ℝ} {K : Set ℝ} {n : ℕ}
    (C : GeoChain z a b K n) : Nonempty (OrderedSegmentView z K n) := by
  induction C with
  | single P =>
    exact ⟨{
      pieces := fun _ => P.domain
      segments := fun _ => GeometricSegment P
      source := fun _ => source_of_piece P
      inside := fun _ => Subset.rfl
      cover := fun x hx => ⟨0,hx⟩
      order := by
        intro i j h
        exact False.elim ((lt_irrefl i) (by simpa only [Subsingleton.elim j i] using h))
    }⟩
  | @cons a b c d K n P hbc hglue T ih =>
    obtain ⟨U⟩ := ih
    let D : Fin (n+1) → Set ℝ := Fin.cases P.domain U.pieces
    let E : Fin (n+1) → Wire 2 := Fin.cases (GeometricSegment P) U.segments
    refine ⟨{
      pieces := D
      segments := E
      source := ?_
      inside := ?_
      cover := ?_
      order := ?_
    }⟩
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
      · exact ⟨0,hx⟩
      · obtain ⟨i,hi⟩ := U.cover x hx
        exact ⟨i.succ,hi⟩
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro h; exact False.elim ((lt_irrefl _) h)
        · intro hij x hx y hy
          exact (P.ordered hx).2.trans (hbc.trans (T.ordered.1 (U.inside j' hy)).1)
      · intro j
        refine Fin.cases ?_ (fun j' => ?_) j
        · intro h; exact False.elim ((not_lt_of_ge (Fin.zero_le _)) h)
        · intro hij
          exact U.order i' j' (Fin.succ_lt_succ_iff.mp hij)

#print axioms GeoChain.toOrderedView
end CWL
