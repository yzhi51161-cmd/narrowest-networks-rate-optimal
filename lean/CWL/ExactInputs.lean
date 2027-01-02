import CWL.PushChronicle
import CWL.PositiveChain

/-! Replay a prescribed sequence of physical primitive domains with exact
source geometry; no re-selection of geometric breakpoints takes place. -/
noncomputable section
open Set CW4
namespace CWL

/-- Extend the next old edge by the preceding original endpoint across a
previously erased input gap. Its geometric segment and support line are
unchanged; its new domain is enlarged by just that existing endpoint.
This lets exact seed-pair visits concatenate without extra geometric tags. -/
def GeoPiece.extendFirst {z : ℝ→V 2} {u a b : ℝ} (Q : GeoPiece z a b)
    (hua : u ≤ a) (he : z u=z a) : GeoPiece z u b :=
  mergeLeftConstant (GeoPiece.point z u) Q hua he rfl

theorem GeoPiece.extendFirst_domain {z : ℝ→V 2} {u a b : ℝ} (Q : GeoPiece z a b)
    (hua : u ≤ a) (he : z u=z a) :
    (Q.extendFirst hua he).domain = {u} ∪ Q.domain := rfl

theorem GeoPiece.extendFirst_geom {z : ℝ→V 2} {u a b : ℝ} (Q : GeoPiece z a b)
    (hua : u ≤ a) (he : z u=z a) :
    GeometricSegment (Q.extendFirst hua he) = GeometricSegment Q := by
  simp [GeometricSegment,he]

/-- Primitive data generated from prescribed consecutive positions on one
old maximal edge. The ordered chunk is justified by the actual image
affine piece, not an independently supplied combinatorial segment. -/
structure PrescribedInput {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℝ→E) (H : Set ℝ) where
  first : ℝ
  last : ℝ
  piece : GeoPiece z first last
  chunk : OrderedChunk z H first last
  same_domain : piece.domain = chunk.domain

/-- A finite sequence of exact prescribed original input pieces. Adjacent
pieces share the same input representative at their boundary. -/
inductive ExactInputs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℝ→E) (H : Set ℝ) :
    ℝ → ℝ → Set ℝ → List (PrescribedInput z H) → Prop
  | nil (a : ℝ) : ExactInputs z H a a {a} []
  | cons {b : ℝ} {K : Set ℝ} {xs : List (PrescribedInput z H)}
      (P : PrescribedInput z H) (T : ExactInputs z H P.last b K xs) :
      ExactInputs z H P.first b (P.piece.domain ∪ K) (P::xs)

/-- The actual chronological push visits have precisely the originally
prescribed domains and endpoint representatives, in the prescribed order. -/
def VisitAgrees {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ→E} {H : Set ℝ} (P : PrescribedInput z H) (V : GeoVisit z) : Prop :=
  V.first=P.first ∧ V.last=P.last ∧ V.piece.domain=P.piece.domain

theorem ExactInputs.append {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ→E} {H : Set ℝ} {a b c : ℝ} {K D : Set ℝ}
    {xs ys : List (PrescribedInput z H)}
    (X : ExactInputs z H a b K xs) (Y : ExactInputs z H b c D ys) :
    ExactInputs z H a c (K∪D) (xs++ys) := by
  have hstart {b c : ℝ} {D : Set ℝ} {ys : List (PrescribedInput z H)}
      (Y : ExactInputs z H b c D ys) : b ∈ D := by
    cases Y with
    | nil a => exact mem_singleton _
    | cons P T => exact Or.inl P.piece.first
  induction X with
  | nil a =>
    have he : ({a} : Set ℝ)∪D=D := union_eq_right.mpr (singleton_subset_iff.mpr (hstart Y))
    simpa only [he,List.nil_append] using Y
  | cons P T ih =>
    rw [union_assoc,List.cons_append]
    exact .cons P (ih Y)

/-- Process arbitrary given exact input visits, preserving their order,
domains and endpoint states. All loop erasures are the actual
EarliestLatest choices. There are precisely as many deletion records as
prescribed primitive visits. -/
theorem ExactInputs.push {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E]
    {z : ℝ→E} {H : Set ℝ} {a b : ℝ} {K : Set ℝ}
    {xs : List (PrescribedInput z H)} (X : ExactInputs z H a b K xs)
    (hz : Continuous z) :
    ∀ {s : ℝ} (S : TraceStack z H s a) {n : ℕ} (C : GeoChain z s a S.domain n),
      ∃ (T : TraceStack z H s b) (m : ℕ) (visits : List (GeoVisit z)),
        T.original=S.original∪K ∧
        T.spans.length=S.spans.length+xs.length ∧
        m≤n+xs.length ∧ GeoChain z s b T.domain m ∧
        PushChronicle z a S.domain visits b T.domain ∧
        List.Forall₂ VisitAgrees xs visits := by
  induction X with
  | nil a =>
    intro s S n C
    have he : S.original∪({a}:Set ℝ)=S.original :=
      union_eq_left.mpr (singleton_subset_iff.mpr (S.retained_original S.last))
    exact ⟨S,n,[],he.symm,by simp,by simp,C,.nil _ _,.nil⟩
  | cons P tail ih =>
    intro s S n C
    obtain ⟨p,q,S',m,he,hdom,hOr,hsp,hm,hC⟩ :=
      S.push_geom_ordered hz C P.chunk P.piece P.same_domain.symm
    let V : GeoVisit z := ⟨P.first,P.last,P.piece,p,q⟩
    obtain ⟨T,m',vs,hO',hN',hm',hC',hL',hA'⟩ := ih S' hC
    refine ⟨T,m',V::vs,?_,?_,?_,hC',?_,.cons ⟨rfl,rfl,rfl⟩ hA'⟩
    · rw [hO',hOr,P.same_domain,union_assoc]
    · rw [hN',hsp]; simp <;> omega
    · simp <;> omega
    · rw [hdom] at hL'
      exact .cons V he hL'

/-- Initial singleton stack, preserving the exact prescribed input list. -/
theorem ExactInputs.run {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E]
    {z : ℝ→E} {H : Set ℝ} {a b : ℝ} {K : Set ℝ}
    {xs : List (PrescribedInput z H)} (X : ExactInputs z H a b K xs)
    (hz : Continuous z) :
    ∃ (T : TraceStack z H a b) (m : ℕ) (visits : List (GeoVisit z)),
      T.original=K ∧ T.spans.length=xs.length ∧
      m≤1+xs.length ∧ GeoChain z a b T.domain m ∧
      PushChronicle z a {a} visits b T.domain ∧ List.Forall₂ VisitAgrees xs visits := by
  have hstart : a∈K := by
    cases X with
    | nil a => exact mem_singleton _
    | cons P T => exact Or.inl P.piece.first
  let S := initialStack z H a
  have C : GeoChain z a a S.domain 1 := .single (GeoPiece.point z a)
  obtain ⟨T,m,vs,hO,hN,hm,hC,hL,hA⟩ := X.push hz S C
  refine ⟨T,m,vs,?_,by simpa [initialStack,S] using hN,hm,hC,hL,hA⟩
  rw [hO]
  exact union_eq_right.mpr (singleton_subset_iff.mpr hstart)


/-- The source endpoints of the prescribed input list are chronological
and connect exactly, including consecutive roots with equal time. -/
def PrescribedConnects {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ→E} {H : Set ℝ} : ℝ → ℝ → List (PrescribedInput z H) → Prop
  | a,b,[] => a=b
  | a,b,P::xs => P.first=a ∧ PrescribedConnects P.last b xs

theorem prescribed_connects_order {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ→E} {H : Set ℝ} {a b : ℝ} {xs : List (PrescribedInput z H)}
    (h : PrescribedConnects a b xs) :
    a≤b ∧ ∀ P ∈ xs, a≤P.first ∧ P.last≤b := by
  induction xs generalizing a with
  | nil =>
    change a=b at h
    exact ⟨h.le,by simp⟩
  | cons Q qs ih =>
    change Q.first=a ∧ PrescribedConnects Q.last b qs at h
    obtain ⟨hQ,hrest⟩ := h
    obtain ⟨h₁,h₂⟩ := ih hrest
    have hQle : Q.first≤Q.last := (Q.piece.ordered Q.piece.first).2
    have haQ : a≤Q.last := by rw [←hQ]; exact hQle
    refine ⟨haQ.trans h₁,?_⟩
    intro P hP
    rcases List.mem_cons.mp hP with he|he
    · subst P; exact ⟨hQ.ge,h₁⟩
    · exact ⟨haQ.trans (h₂ P he).1,(h₂ P he).2⟩

/-- If the prescribed pieces are the consecutive closed clips of a compact
old domain (which may have earlier holes), their exact original union is
the whole old domain. This turns the actual seed-path construction into
an instance of ExactInputs without a membership assumption on samples. -/
theorem exactInputs_of_connected_clips {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ→E} {H : Set ℝ} {a b : ℝ} {K : Set ℝ}
    {xs : List (PrescribedInput z H)}
    (hconn : PrescribedConnects a b xs) (horder : K ⊆ Icc a b)
    (ha : a ∈ K) (hb : b ∈ K)
    (hclip : ∀ P ∈ xs, P.piece.domain=K∩Icc P.first P.last) :
    ExactInputs z H a b K xs := by
  induction xs generalizing a K with
  | nil =>
    change a=b at hconn
    subst b
    have he : K={a} := by
      ext x
      constructor
      · intro hx; exact mem_singleton_iff.mpr (le_antisymm (horder hx).2 (horder hx).1)
      · intro hx; exact (mem_singleton_iff.mp hx).symm ▸ ha
    rw [he]
    exact .nil _
  | cons P ps ih =>
    change P.first=a ∧ PrescribedConnects P.last b ps at hconn
    obtain ⟨hfirst,hconn⟩ := hconn
    have hP := hclip P (by simp)
    have hc : P.last∈K := by
      have h := P.piece.last
      rw [hP] at h; exact h.1
    have hca : a≤P.last := by rw [←hfirst]; exact (P.piece.ordered P.piece.first).2
    have hcb : P.last≤b := (horder hc).2
    let D := K ∩ Icc P.last b
    have htail : ∀ Q∈ps, Q.piece.domain=D∩Icc Q.first Q.last := by
      intro Q hQ
      have hQorder := (prescribed_connects_order hconn).2 Q hQ
      rw [hclip Q (by simp [hQ])]
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1,hQorder.1.trans hx.2.1,hx.2.2.trans hQorder.2⟩,hx.2⟩
      · intro hx; exact ⟨hx.1.1,hx.2⟩
    have T := ih hconn (show D⊆Icc P.last b from inter_subset_right)
      (show P.last∈D from ⟨hc,le_rfl,hcb⟩)
      (show b∈D from ⟨hb,hcb,le_rfl⟩) htail
    have hcover : P.piece.domain∪D=K := by
      rw [hP]; ext x; constructor
      · rintro (h|h) <;> exact h.1
      · intro hx
        by_cases h : x≤P.last
        · exact Or.inl ⟨hx,by rw [hfirst]; exact (horder hx).1,h⟩
        · exact Or.inr ⟨hx,le_of_not_ge h,(horder hx).2⟩
    rw [←hcover,←hfirst]
    exact .cons P T


end CWL
#print axioms CWL.GeoPiece.extendFirst_domain
#print axioms CWL.ExactInputs.push
#print axioms CWL.ExactInputs.run

#print axioms CWL.exactInputs_of_connected_clips
