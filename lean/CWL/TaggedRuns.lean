import CWL.TaggedTrace
import CWL.CanonicalArcCore

/-! Exact physical domains of chronological maximal runs. A consecutive
slice of the actual retained raw trace is itself a genuine trace; if all
its raw records lie on one carrier, merge produces a single GeoPiece
without filling in any of the previously erased original-input gaps. -/
noncomputable section
open Set CW4 CWL.Geometry
namespace CWL

theorem TaggedTrace.run_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) : ps ≠ [] := by cases T <;> simp

theorem TaggedTrace.run_endpoint_bounds {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) :
    (ps.head T.run_nonempty).lo = a ∧ (ps.getLast T.run_nonempty).hi = b := by
  induction T with
  | single P id hdom => simp [GeoPiece.record]
  | cons P id hdom hbc hg Tail ih =>
    exact ⟨rfl,by rw [List.getLast_cons Tail.run_nonempty]; exact ih.2⟩

theorem TaggedTrace.run_record_geo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) :
    ∀ p ∈ ps, ∃ P : GeoPiece z p.lo p.hi,
      P.domain = orig p.source ∩ Icc p.lo p.hi ∧ P.domain ⊆ K := by
  induction T with
  | single P id hdom =>
    intro p hp; have he := List.mem_singleton.mp hp; subst p; exact ⟨P,hdom,Subset.rfl⟩
  | cons P id hdom hbc hg T ih =>
    intro p hp
    rcases List.mem_cons.mp hp with h|h
    · subst p; exact ⟨P,hdom,subset_union_left⟩
    · obtain ⟨Q,hQ,hsub⟩ := ih p h
      exact ⟨Q,hQ,hsub.trans subset_union_right⟩

theorem TaggedTrace.run_record_order {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) : ps.Pairwise (fun p q => p.hi ≤ q.lo) := by
  induction T with
  | single P id hdom => simp
  | cons P id hdom hbc hg T ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro p hp
    obtain ⟨Q,_,hsub⟩ := T.run_record_geo p hp
    exact hbc.trans (T.chain.ordered.1 (hsub Q.first)).1

theorem TaggedTrace.take_records {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) :
    ∀ u v : List Piece, ps=u++v → u≠[] →
      ∃ c K', TaggedTrace z orig a c K' u ∧ K' ⊆ K := by
  induction T with
  | single P id hdom =>
    intro u v h hu
    cases u with
    | nil => contradiction
    | cons q qs =>
      have hh := List.cons.inj h
      have ht : qs=[] ∧ v=[] := by simpa using hh.2.symm
      have he := hh.1; subst q; rw [ht.1]
      exact ⟨_,_,.single P id hdom,Subset.rfl⟩
  | cons P id hdom hbc hg Tail ih =>
    intro u v h hu
    cases u with
    | nil => contradiction
    | cons q qs =>
      have hh := List.cons.inj h
      have he := hh.1; subst q
      by_cases hq : qs=[]
      · rw [hq]; exact ⟨_,_,.single P id hdom,subset_union_left⟩
      · obtain ⟨d,K',T',hsub⟩ := ih qs v hh.2 hq
        refine ⟨d,_,.cons P id hdom hbc hg T',?_⟩
        exact union_subset_union Subset.rfl hsub

theorem TaggedTrace.drop_records {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) :
    ∀ u v : List Piece, ps=u++v → v≠[] →
      ∃ c K', TaggedTrace z orig c b K' v ∧ K' ⊆ K := by
  induction T with
  | single P id hdom =>
    intro u v h hv
    cases u with
    | nil =>
      simp only [List.nil_append] at h; subst v
      exact ⟨_,_,.single P id hdom,Subset.rfl⟩
    | cons q qs =>
      have hh := List.cons.inj h
      have ht : qs=[] ∧ v=[] := by simpa using hh.2.symm
      exact False.elim (hv ht.2)
  | cons P id hdom hbc hg Tail ih =>
    intro u v h hv
    cases u with
    | nil =>
      simp only [List.nil_append] at h; subst v
      exact ⟨_,_,.cons P id hdom hbc hg Tail,Subset.rfl⟩
    | cons q qs =>
      have hh := List.cons.inj h
      obtain ⟨d,K',T',hsub⟩ := ih qs v hh.2 hv
      exact ⟨d,K',T',hsub.trans subset_union_right⟩

/-- Every nonempty consecutive slice has its exact physical support on the
same true state function, including any omitted original-input gaps. -/
theorem TaggedTrace.subtrace {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) (pre middle post : List Piece)
    (hm : middle≠[]) (h : ps=pre++middle++post) :
    ∃ K', TaggedTrace z orig (middle.head hm).lo (middle.getLast hm).hi K' middle ∧ K'⊆K := by
  have hv : middle++post ≠ [] := by intro he; exact hm (List.append_eq_nil_iff.mp he).1
  obtain ⟨c,D,T',hD⟩ := T.drop_records pre (middle++post) (by simpa only [List.append_assoc] using h) hv
  obtain ⟨d,F,T'',hF⟩ := T'.take_records middle post rfl hm
  obtain ⟨ha,hb⟩ := T''.run_endpoint_bounds
  refine ⟨F,?_,hF.trans hD⟩
  simpa only [ha,hb] using T''

theorem GeoPiece.carrier_from_ends {z : ℝ→V 2} {a b : ℝ} (P : GeoPiece z a b)
    (e : Wire 2) (ha : z a ∈ range e.atParam) (hb : z b ∈ range e.atParam) :
    ∀ x ∈ P.domain, z x ∈ range e.atParam := by
  intro x hx
  by_cases hne : z a = z b
  · rw [P.constant_value hne x hx]; exact ha
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have hd : P.τ b-P.τ a≠0 := sub_ne_zero.mpr (P.nonconstant_coord hne).2.ne.symm
  refine ⟨u+(P.τ x-P.τ a)/(P.τ b-P.τ a)*(v-u),?_⟩
  funext j
  have h₁ := congrFun ((P.affine a P.first).symm.trans hu.symm) j
  have h₂ := congrFun ((P.affine b P.last).symm.trans hv.symm) j
  rw [P.affine x hx]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Wire.atParam_coord] at h₁ h₂ ⊢
  field_simp [hd]
  linear_combination (P.τ x-P.τ b)*h₁ + (P.τ a-P.τ x)*h₂

/-- Two consecutive real pieces supported on one common carrier merge.
This invokes the no-return lemma, rather than incorrectly assuming that
merely touching and being collinear excludes reversal. -/
theorem GeoPiece.merge_same_carrier {z : ℝ→V 2} {a b c d : ℝ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d) (ord : b≤c) (glue : z b=z c)
    (hn : NoReturn z (P.domain∪Q.domain))
    (e : Wire 2) (ha : z a ∈ range e.atParam) (hb : z b ∈ range e.atParam)
    (hc : z c ∈ range e.atParam) (hd : z d ∈ range e.atParam) :
    ∃ R : GeoPiece z a d, R.domain=P.domain∪Q.domain := by
  have h : z a=z b ∨ z c=z d ∨ ∃ r s : ℝ, Q.base=P.base+r • P.dir ∧ Q.dir=s • P.dir := by
    by_cases hP : z a=z b
    · exact Or.inl hP
    by_cases hQ : z c=z d
    · exact Or.inr (Or.inl hQ)
    obtain ⟨u,hu⟩ := ha; obtain ⟨v,hv⟩ := hb
    obtain ⟨s,hs⟩ := hc; obtain ⟨t,ht⟩ := hd
    have hh : cross (z b-z a) (z d-z c)=0 := by
      rw [←hu,←hv,←hs,←ht]
      simp only [cross,Pi.sub_apply,Wire.atParam_coord]; ring
    have hr : ∃ r : ℝ, Q.dir=r • P.dir := by
      by_contra nh; exact P.secant_cross_ne Q hP hQ nh hh
    obtain ⟨r,hr⟩ := hr
    obtain ⟨k,hk⟩ := P.collinear_base Q glue hr
    exact Or.inr (Or.inr ⟨k,r,hk,hr⟩)
  obtain ⟨R,hR,_⟩ := P.merge_collinear Q ord glue hn h
  exact ⟨R,hR⟩

theorem GeoChain.merge_same_carrier {z : ℝ→V 2} {a b : ℝ} {K : Set ℝ} {n : ℕ}
    (C : GeoChain z a b K n) (hn : NoReturn z K)
    (e : Wire 2) (cover : ∀ x ∈ K, z x ∈ range e.atParam) :
    ∃ P : GeoPiece z a b, P.domain=K := by
  induction C with
  | single P => exact ⟨P,rfl⟩
  | @cons a b c d K n P ord glue Tail ih =>
    obtain ⟨Q,hQ⟩ := ih (noReturn_mono hn subset_union_right) (fun x hx => cover x (Or.inr hx))
    have hh : NoReturn z (P.domain∪Q.domain) := by rw [hQ]; exact hn
    obtain ⟨R,hR⟩ := P.merge_same_carrier Q ord glue hh e (cover _ (Or.inl P.first))
      (cover _ (Or.inl P.last)) (cover _ (Or.inr (hQ ▸ Q.first))) (cover _ (Or.inr (hQ ▸ Q.last)))
    exact ⟨R,hR.trans (by rw [hQ])⟩

def recordUnion (orig : ℕ→Set ℝ) (ps : List Piece) : Set ℝ :=
  ⋃ p ∈ ps, orig p.source ∩ Icc p.lo p.hi

/-- The actual run is a single GeoPiece on the full union of the original
domains of its consecutive raw records. Each member sample is preserved. -/
theorem TaggedTrace.run_piece {z : ℝ→V 2} {orig : ℕ→Set ℝ}
    {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) (hn : NoReturn z K)
    (pre middle post : List Piece) (hm : middle≠[]) (h : ps=pre++middle++post)
    (e : Wire 2)
    (he : ∀ p ∈ middle, z p.lo ∈ range e.atParam ∧ z p.hi ∈ range e.atParam) :
    ∃ P : GeoPiece z (middle.head hm).lo (middle.getLast hm).hi,
      P.domain=recordUnion orig middle ∧ P.domain⊆K := by
  obtain ⟨D,T',hD⟩ := T.subtrace pre middle post hm h
  have hcover : ∀ x ∈ D, z x ∈ range e.atParam := by
    intro x hx
    rw [T'.record_domain] at hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨Q,hQ,_⟩ := T'.run_record_geo p hp
    exact Q.carrier_from_ends e (he p hp).1 (he p hp).2 x (hQ.symm ▸ hx)
  obtain ⟨R,hR⟩ := T'.chain.merge_same_carrier (noReturn_mono hn hD) e hcover
  exact ⟨R,hR.trans T'.record_domain,hR.symm ▸ hD⟩

/-- Consecutive disjoint run slices inherit chronology in the original
input, independent of the length of any holes in their domains. -/
theorem TaggedTrace.run_pair_ordered {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ→E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps)
    (pre run₁ gap run₂ post : List Piece) (h₁ : run₁≠[]) (h₂ : run₂≠[])
    (h : ps=pre++run₁++gap++run₂++post) :
    (run₁.getLast h₁).hi ≤ (run₂.head h₂).lo := by
  have hh := T.run_record_order
  rw [h] at hh
  have h' : ((pre++run₁)++(gap++run₂++post)).Pairwise (fun p q : Piece => p.hi ≤ q.lo) := by
    simpa only [List.append_assoc] using hh
  exact (List.pairwise_append.mp h').2.2 _ (List.mem_append.mpr (Or.inr (List.getLast_mem h₁))) _
    (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.head_mem h₂)))))

#print axioms TaggedTrace.subtrace
#print axioms TaggedTrace.run_piece
#print axioms TaggedTrace.run_pair_ordered
end CWL
