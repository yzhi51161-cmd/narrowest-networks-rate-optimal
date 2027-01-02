import CWL.ArcMerge
import CWL.StackReplay

/-! Actual compact original-input source domains attached to the finite
chronological crop/append record. Crops preserve a source's single contiguous
slice even when the original domain has earlier holes. -/
noncomputable section
open Set CW4
open CWL.Geometry
namespace CWL

def GeoPiece.record {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} (P : GeoPiece z a b) (id : ℕ) : Piece :=
  ⟨id,a,b,(P.ordered P.first).2⟩

/-- Provenance stores the original domain of the primitive source, and
not merely the numerical endpoints of the surviving geometric segment. -/
inductive TaggedTrace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℝ → E) (orig : ℕ → Set ℝ) : ℝ → ℝ → Set ℝ → List Piece → Prop
  | single {a b : ℝ} (P : GeoPiece z a b) (id : ℕ)
      (hdom : P.domain = orig id ∩ Icc a b) :
      TaggedTrace z orig a b P.domain [P.record id]
  | cons {a b c d : ℝ} {K : Set ℝ} {ps : List Piece}
      (P : GeoPiece z a b) (id : ℕ) (hdom : P.domain = orig id ∩ Icc a b)
      (hbc : b ≤ c) (hglue : z b = z c)
      (T : TaggedTrace z orig c d K ps) :
      TaggedTrace z orig a d (P.domain ∪ K) (P.record id :: ps)

theorem TaggedTrace.chain {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) : GeoChain z a b K ps.length := by
  induction T with
  | single P _ _ => exact .single P
  | cons P _ _ hbc hg _ ih => exact .cons P hbc hg ih

theorem TaggedTrace.record_domain {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) :
    K = ⋃ p ∈ ps, orig p.source ∩ Icc p.lo p.hi := by
  induction T with
  | single P id hdom =>
    simpa only [List.mem_singleton, iUnion_iUnion_eq_left,GeoPiece.record] using hdom
  | cons P id hdom hbc hg Tail ih =>
    rw [hdom,ih]
    ext x
    simp only [mem_union,mem_inter_iff,mem_Icc,mem_iUnion,List.mem_cons,GeoPiece.record]
    constructor
    · rintro (hx|⟨p,hp,hm⟩)
      · exact ⟨P.record id,Or.inl rfl,hx⟩
      · exact ⟨p,Or.inr hp,hm⟩
    · rintro ⟨p,(h|h),hx⟩
      · subst p; exact Or.inl hx
      · exact Or.inr ⟨p,h,hx⟩

/-- Prefix clipping of one primitive record is exactly the abstract
chronological crop, with true original-input endpoints. -/
theorem GeoPiece.record_clip_prefix {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b c : ℝ} (P : GeoPiece z a b) (id : ℕ)
    (hc : c ∈ P.domain) :
    (P.clip P.first hc (P.ordered hc).1).record id = (P.record id).crop c := by
  have he : max a (min c b) = c := by rw [min_eq_left (P.ordered hc).2,max_eq_right (P.ordered hc).1]
  simp [GeoPiece.record,Piece.crop,he]

/-- Crop at the first original-domain occurrence containing c. This
includes degenerate pieces and shared boundary representatives. -/
theorem TaggedTrace.prefix {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) :
    ∀ c ∈ K, ∃ qs, TaggedTrace z orig a c (K ∩ Iic c) qs ∧ Crop ps qs := by
  induction T with
  | @single a b P id hdom =>
    intro c hc
    let Q := P.clip P.first hc (P.ordered hc).1
    have hQ : Q.domain = P.domain ∩ Iic c := by
      ext x; constructor
      · intro hx; exact ⟨hx.1,hx.2.2⟩
      · intro hx; exact ⟨hx.1,(P.ordered hx.1).1,hx.2⟩
    have hQorig : Q.domain = orig id ∩ Icc a c := by
      rw [hQ,hdom]
      ext x; simp only [mem_inter_iff,mem_Icc,mem_Iic]
      constructor
      · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
      · exact fun h => ⟨⟨h.1,h.2.1,h.2.2.trans (P.ordered hc).2⟩,h.2.2⟩
    refine ⟨[Q.record id],?_,?_⟩
    · rw [←hQ]; exact .single Q id hQorig
    · rw [P.record_clip_prefix id hc]
      exact Crop.edge [] (P.record id) [] c
  | @cons a b c d K ps P id hdom hbc hg T ih =>
    intro r hr
    by_cases hrP : r ∈ P.domain
    · let Q := P.clip P.first hrP (P.ordered hrP).1
      have hQ : Q.domain = (P.domain ∪ K) ∩ Iic r := by
        ext x
        constructor
        · intro hx; exact ⟨Or.inl hx.1,hx.2.2⟩
        · rintro ⟨(hx|hx),hxr⟩
          · exact ⟨hx,(P.ordered hx).1,hxr⟩
          · have hx' := T.chain.ordered.1 hx
            have hxr' : r ≤ x := (P.ordered hrP).2.trans (hbc.trans hx'.1)
            have he : x = r := le_antisymm hxr hxr'
            exact ⟨he.symm ▸ hrP,he.symm ▸ (P.ordered hrP).1,hxr⟩
      have hQorig : Q.domain = orig id ∩ Icc a r := by
        change P.domain ∩ Icc a r = _
        rw [hdom]
        ext x; simp only [mem_inter_iff,mem_Icc]
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · exact fun h => ⟨⟨h.1,h.2.1,h.2.2.trans (P.ordered hrP).2⟩,h.2⟩
      refine ⟨[Q.record id],?_,?_⟩
      · rw [←hQ]; exact .single Q id hQorig
      · rw [P.record_clip_prefix id hrP]
        exact Crop.edge [] (P.record id) ps r
    · have hrK := hr.resolve_left hrP
      obtain ⟨qs,T',hcrop⟩ := ih r hrK
      have he : (P.domain ∪ K) ∩ Iic r = P.domain ∪ (K ∩ Iic r) := by
        ext x
        constructor
        · rintro ⟨(hx|hx),hxr⟩
          · exact Or.inl hx
          · exact Or.inr ⟨hx,hxr⟩
        · rintro (hx|hx)
          · exact ⟨Or.inl hx,(P.ordered hx).2.trans (hbc.trans (T.chain.ordered.1 hrK).1)⟩
          · exact ⟨Or.inr hx.1,hx.2⟩
      refine ⟨P.record id::qs,?_,hcrop.cons _⟩
      rw [he]
      exact .cons P id hdom hbc hg T'

theorem TaggedTrace.append {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b c d : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) (Q : GeoPiece z c d) (id : ℕ)
    (hdom : Q.domain = orig id ∩ Icc c d)
    (hbc : b ≤ c) (hg : z b = z c) :
    TaggedTrace z orig a d (K ∪ Q.domain) (ps++[Q.record id]) := by
  induction T with
  | single P tag hP => exact .cons P tag hP hbc hg (.single Q id hdom)
  | @cons a b t u K ps P tag hP hbt hge T ih =>
    rw [union_assoc]
    exact .cons P tag hP hbt hge (ih hbc hg)

/-- One actual trim/push preserves the original-domain provenance and
is represented by exactly one geometric source record for the incoming
suffix. Zero-length records are allowed; these may later be suppressed. -/
theorem TaggedTrace.push {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a u v : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a u K ps) (Q : GeoPiece z u v) (id : ℕ)
    (hdom : Q.domain = orig id)
    {c d : ℝ} (hc : c ∈ K) (hd : d ∈ Q.domain) (he : z c = z d) :
    ∃ qs, ∃ h : d ≤ v,
      Crop ps qs ∧ TaggedTrace z orig a v (trimTrace K Q.domain c d)
        (qs++[⟨id,d,v,h⟩]) := by
  obtain ⟨qs,T',hcrop⟩ := T.prefix c hc
  let R := Q.clip hd Q.last (Q.ordered hd).2
  have hcd : c ≤ d := (T.chain.ordered.1 hc).2.trans (Q.ordered hd).1
  have hr : R.domain = Q.domain ∩ Ici d := by
    ext x; constructor
    · intro hx; exact ⟨hx.1,hx.2.1⟩
    · intro hx; exact ⟨hx.1,hx.2,(Q.ordered hx.1).2⟩
  have hR : R.domain = orig id ∩ Icc d v := by
    change Q.domain ∩ Icc d v = _
    rw [hdom]
  have H := T'.append R id hR hcd he
  exact ⟨qs,(Q.ordered hd).2,hcrop,by simpa only [hr,trimTrace,GeoPiece.record] using H⟩

theorem TaggedTrace.push_unique_source {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a u v : ℝ} {K : Set ℝ} {ps : List Piece} {n : ℕ}
    (T : TaggedTrace z orig a u K ps) (H : Chronological n ps)
    (Q : GeoPiece z u v) (hdom : Q.domain = orig n)
    {c d : ℝ} (hc : c ∈ K) (hd : d ∈ Q.domain) (he : z c = z d) :
    ∃ rs, TaggedTrace z orig a v (trimTrace K Q.domain c d) rs ∧
      Chronological (n+1) rs := by
  obtain ⟨qs,hv,hcrop,T'⟩ := T.push Q n hdom hc hd he
  exact ⟨_,T',H.push hcrop _ _ _⟩


/-- Every actual chronological record has a genuine affine-piece witness.
The returned domain is exactly its source domain clipped by its endpoints. -/
theorem TaggedTrace.record_geo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) :
    ∀ p ∈ ps, ∃ P : GeoPiece z p.lo p.hi,
      P.domain = orig p.source ∩ Icc p.lo p.hi ∧ P.domain ⊆ K := by
  induction T with
  | single P id hdom =>
    intro p hp
    have h := List.mem_singleton.mp hp
    subst p
    exact ⟨P,hdom,Subset.rfl⟩
  | cons P id hdom hbc hg T ih =>
    intro p hp
    rcases List.mem_cons.mp hp with h|h
    · subst p; exact ⟨P,hdom,subset_union_left⟩
    · obtain ⟨Q,hQ,hsub⟩ := ih p h
      exact ⟨Q,hQ,hsub.trans subset_union_right⟩

/-- Retained records are ordered in the original input; their scalar
intervals overlap only at shared boundaries. -/
theorem TaggedTrace.record_order {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) : ps.Pairwise (fun p q => p.hi ≤ q.lo) := by
  induction T with
  | single P id hdom => simp
  | cons P id hdom hbc hg T ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih⟩
    intro p hp
    obtain ⟨Q,hQ,hsub⟩ := T.record_geo p hp
    exact hbc.trans (T.chain.ordered.1 (hsub Q.first)).1

/-- A sample lying in exactly one source's original input domain must
survive under that very source label. The record is unique by the
chronological stack theorem, even if many primitives share a line. -/
theorem TaggedTrace.surviving_source {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece} {n : ℕ}
    (T : TaggedTrace z orig a b K ps) (H : Chronological n ps)
    {x : ℝ} (hx : x ∈ K) (id : ℕ)
    (huniq : ∀ i < n, x ∈ orig i → i=id) :
    ∃ i : Fin ps.length, ps[i.val].source = id ∧
      x ∈ orig (ps[i.val].source) ∩ Icc ps[i.val].lo ps[i.val].hi ∧
      ∀ j : Fin ps.length, ps[j.val].source = id → j=i := by
  rw [T.record_domain] at hx
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
  have hlt : p.source < n := H.id_invariant.2 p.source (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have he : p.source=id := huniq _ hlt hx.1
  have hi' : ps[i.val] = p := hi
  have he' : ps[i.val].source = id := by rw [hi']; exact he
  refine ⟨i,he',by rw [hi']; exact hx,?_⟩
  intro j hj
  exact H.unique_slot (hj.trans he'.symm)


end CWL
#print axioms CWL.TaggedTrace.record_domain
#print axioms CWL.TaggedTrace.prefix
#print axioms CWL.TaggedTrace.push_unique_source

#print axioms CWL.TaggedTrace.record_geo
#print axioms CWL.TaggedTrace.record_order
#print axioms CWL.TaggedTrace.surviving_source
