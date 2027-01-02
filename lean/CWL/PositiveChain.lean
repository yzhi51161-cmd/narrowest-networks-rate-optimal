import CWL.ChainView

/-! A geometric footprint list with exact source domains. Constant
occurrences may be absorbed into neighboring pieces without losing
any original input representative or changing a positive segment. -/
noncomputable section
namespace CWL
open CW4 Set Geometry

inductive GeoTraceList (z : ℝ → V 2) : ℝ → ℝ → Set ℝ → List (Wire 2) → Prop
  | single {a b : ℝ} (P : GeoPiece z a b) :
      GeoTraceList z a b P.domain [GeometricSegment P]
  | cons {a b c d : ℝ} {K : Set ℝ} {ls : List (Wire 2)}
      (P : GeoPiece z a b) (hbc : b ≤ c) (hglue : z b = z c)
      (tail : GeoTraceList z c d K ls) :
      GeoTraceList z a d (P.domain ∪ K) (GeometricSegment P :: ls)

theorem GeoTraceList.chain {z : ℝ → V 2} {a b : ℝ} {K : Set ℝ} {ls : List (Wire 2)}
    (T : GeoTraceList z a b K ls) : GeoChain z a b K ls.length := by
  induction T with
  | single P => exact .single P
  | cons P hbc hg T ih => exact .cons P hbc hg ih

theorem GeoChain.toTraceList {z : ℝ → V 2} {a b : ℝ} {K : Set ℝ} {n : ℕ}
    (T : GeoChain z a b K n) : ∃ ls : List (Wire 2), ls.length=n ∧ GeoTraceList z a b K ls := by
  induction T with
  | single P => exact ⟨_,rfl,.single P⟩
  | cons P hbc hg T ih =>
    obtain ⟨ls,hls,ht⟩ := ih
    exact ⟨_,by simp [hls],.cons P hbc hg ht⟩

def mergeLeftConstant {z : ℝ → V 2} {a b c d : ℝ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hbc : b ≤ c) (hg : z b = z c) (he : z a = z b) :
    GeoPiece z a d :=
  (P.constant_on Q.base Q.dir (Q.τ c) (fun x hx => by
    rw [←Q.affine c Q.first,←hg,←he]
    exact P.constant_value he x hx)).merge_aligned Q hbc rfl rfl rfl

def mergeRightConstant {z : ℝ → V 2} {a b c d : ℝ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hbc : b ≤ c) (hg : z b = z c) (he : z c = z d) :
    GeoPiece z a d :=
  P.merge_aligned (Q.constant_on P.base P.dir (P.τ b) (fun x hx => by
    rw [←P.affine b P.last,hg]
    exact Q.constant_value he x hx)) hbc rfl rfl rfl

@[simp] theorem mergeLeftConstant_domain {z : ℝ → V 2} {a b c d : ℝ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hbc : b ≤ c) (hg : z b = z c) (he : z a = z b) :
    (mergeLeftConstant P Q hbc hg he).domain = P.domain ∪ Q.domain := rfl

@[simp] theorem mergeRightConstant_domain {z : ℝ → V 2} {a b c d : ℝ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hbc : b ≤ c) (hg : z b = z c) (he : z c = z d) :
    (mergeRightConstant P Q hbc hg he).domain = P.domain ∪ Q.domain := rfl

theorem mergeLeftConstant_segment {z : ℝ → V 2} {a b c d : ℝ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hbc : b ≤ c) (hg : z b = z c) (he : z a = z b) :
    GeometricSegment (mergeLeftConstant P Q hbc hg he) = GeometricSegment Q := by
  simp [GeometricSegment,he,hg]

theorem mergeRightConstant_segment {z : ℝ → V 2} {a b c d : ℝ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hbc : b ≤ c) (hg : z b = z c) (he : z c = z d) :
    GeometricSegment (mergeRightConstant P Q hbc hg he) = GeometricSegment P := by
  simp [GeometricSegment,←he,←hg]

/-- Absorbing a constant input-domain prefix into the first edge does not
change the list of geometric footprints. -/
theorem GeoTraceList.prepend_constant {z : ℝ → V 2} {a b c d : ℝ} {K : Set ℝ} {ls : List (Wire 2)}
    (P : GeoPiece z a b) (hbc : b ≤ c) (hg : z b = z c) (he : z a = z b)
    (T : GeoTraceList z c d K ls) : GeoTraceList z a d (P.domain∪K) ls := by
  cases T with
  | single Q =>
    let R := mergeLeftConstant P Q hbc hg he
    exact (by simpa only [R,mergeLeftConstant_domain,mergeLeftConstant_segment] using (GeoTraceList.single R))
  | @cons c f g d K ls Q hfg hglue T =>
    let R := mergeLeftConstant P Q hbc hg he
    have H := GeoTraceList.cons R hfg hglue T
    simpa only [R,mergeLeftConstant_domain,mergeLeftConstant_segment,union_assoc] using H

private def constantWholePiece {z : ℝ → V 2} {a b : ℝ} {K : Set ℝ} {n : ℕ}
    (T : GeoChain z a b K n) (hn : NoReturn z K) (he : z a = z b) : GeoPiece z a b where
  domain := K
  compact := T.compact
  ordered := T.ordered.1
  first := T.ordered.2.1
  last := T.ordered.2.2
  τ := fun _ => 0
  base := z a
  dir := 0
  mono := fun _ _ _ _ _ => le_rfl
  filled := by
    intro x hx y hy hxy t ht
    exact ⟨x,⟨hx,le_rfl,hxy⟩,le_antisymm ht.1 ht.2⟩
  affine := by
    intro x hx
    simpa using hn T.ordered.2.1 T.ordered.2.2 hx (T.ordered.1 hx).1 (T.ordered.1 hx).2 he

def keepNonconstant (ls : List (Wire 2)) : List (Wire 2) := by
  classical
  exact ls.filter (fun e => e.dir ≠ 0)

theorem keepNonconstant_cons_const {z : ℝ → V 2} {a b : ℝ}
    (P : GeoPiece z a b) (he : z a=z b) (ls : List (Wire 2)) :
    keepNonconstant (GeometricSegment P :: ls) = keepNonconstant ls := by
  classical
  simp [keepNonconstant,GeometricSegment,he]

theorem keepNonconstant_cons_nonconst {z : ℝ → V 2} {a b : ℝ}
    (P : GeoPiece z a b) (he : z a≠z b) (ls : List (Wire 2)) :
    keepNonconstant (GeometricSegment P :: ls) = GeometricSegment P :: keepNonconstant ls := by
  classical
  simp [keepNonconstant,GeometricSegment,sub_eq_zero,ne_comm,he]

theorem GeoTraceList.all_constant_filter {z : ℝ → V 2} {a b : ℝ} {K : Set ℝ} {ls : List (Wire 2)}
    (T : GeoTraceList z a b K ls)
    (hc : ∀ x ∈ K, z x=z a) : keepNonconstant ls = [] := by
  induction T with
  | single P =>
    rw [keepNonconstant_cons_const P (hc _ P.last).symm]
    rfl
  | @cons a b c d K ls P hbc hg T ih =>
    rw [keepNonconstant_cons_const P (hc b (Or.inl P.last)).symm]
    apply ih
    intro x hx
    exact (hc x (Or.inr hx)).trans (hc c (Or.inr T.chain.ordered.2.1)).symm

/-- On a non-returning chain with distinct endpoints, dropping every
zero-length segment from the geometric list leaves a chain covering
exactly the same original input domain. Dropped constant representatives
are absorbed into adjacent positive pieces, rather than forgotten. -/
theorem GeoTraceList.suppress_constants {z : ℝ → V 2} {a b : ℝ} {K : Set ℝ} {ls : List (Wire 2)}
    (T : GeoTraceList z a b K ls) (hn : NoReturn z K) (he : z a ≠ z b) :
    GeoTraceList z a b K (keepNonconstant ls) := by
  induction T with
  | single P =>
    rw [keepNonconstant_cons_nonconst P he]
    exact .single P
  | @cons a b c d K ls P hbc hg T ih =>
    have hnT := noReturn_mono hn subset_union_right
    by_cases ht : z c = z d
    · have hP : z a ≠ z b := by
        intro e; exact he (e.trans (hg.trans ht))
      let Q := constantWholePiece T.chain hnT ht
      let R := mergeRightConstant P Q hbc hg ht
      have hfilter : keepNonconstant ls = [] := T.all_constant_filter (fun x hx =>
        hnT T.chain.ordered.2.1 T.chain.ordered.2.2 hx (T.chain.ordered.1 hx).1 (T.chain.ordered.1 hx).2 ht)
      rw [keepNonconstant_cons_nonconst P hP,hfilter]
      have H := GeoTraceList.single R
      simpa only [R,mergeRightConstant_domain,mergeRightConstant_segment,Q,constantWholePiece] using H
    · have H := ih hnT ht
      by_cases hp : z a=z b
      · rw [keepNonconstant_cons_const P hp]
        exact H.prepend_constant P hbc hg hp
      · rw [keepNonconstant_cons_nonconst P hp]
        exact .cons P hbc hg H

#print axioms GeoTraceList.suppress_constants
end CWL
