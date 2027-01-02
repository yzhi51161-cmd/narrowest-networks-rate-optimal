import CWL.TaggedTrace
import CWL.PositiveChain
import CWL.OrderedPush

noncomputable section
open Set CW4 CWL.Geometry
namespace CWL

/-- View each actual raw interval record as its oriented geometric
segment, preserving the chronological primitive source ID. -/
def recordWire (z : ℝ→V 2) (p : Piece) : Wire 2 :=
  ⟨z p.lo,z p.hi-z p.lo⟩

def rawGeometry (z : ℝ→V 2) (ps : List Piece) : List (ℕ × Wire 2) :=
  ps.map (fun p => (p.source,recordWire z p))

def movingGeometry (ls : List (ℕ × Wire 2)) : List (ℕ × Wire 2) := by
  classical
  exact ls.filter (fun p => p.2.dir ≠ 0)

theorem movingGeometry_append (xs ys : List (ℕ × Wire 2)) :
    movingGeometry (xs++ys) = movingGeometry xs++movingGeometry ys := by
  classical
  simp [movingGeometry]

theorem TaggedTrace.toGeoTraceList {z : ℝ→V 2} {orig : ℕ→Set ℝ}
    {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) :
    GeoTraceList z a b K ((rawGeometry z ps).map Prod.snd) := by
  induction T with
  | single P id hdom =>
    exact .single P
  | cons P id hdom hbc hg T ih =>
    exact .cons P hbc hg ih

/-- Geometric containment of a point in a closed oriented segment. -/
def PointInSegment (e : Wire 2) (p : V 2) : Prop :=
  ∃ t ∈ Icc (0:ℝ) 1, e.atParam t = p

/-- Prefix of the raw geometric list through the first positive
segment meeting a specified point. Constant records carry no geometric
length and are suppressed. The source of a cropped segment is unchanged. -/
def prefixTagged (p : V 2) : List (ℕ × Wire 2) → List (ℕ × Wire 2)
  | [] => []
  | e::es => by
      classical
      exact if e.2.dir = 0 then prefixTagged p es
        else if PointInSegment e.2 p then movingGeometry [(e.1,⟨e.2.base,p-e.2.base⟩)]
        else e::prefixTagged p es


/-- Prefix through the first raw segment that contains the contact;
unlike the positive-only prefix, it keeps the final zero-length record. -/
def prefixAllTagged (p : V 2) : List (ℕ × Wire 2) → List (ℕ × Wire 2)
  | [] => []
  | e::es => by
      classical
      exact if PointInSegment e.2 p then [(e.1,⟨e.2.base,p-e.2.base⟩)]
        else e::prefixAllTagged p es

theorem GeoPiece.point_mem_segment {z : ℝ→V 2} {a b : ℝ}
    (P : GeoPiece z a b) {x : ℝ} (hx : x ∈ P.domain) :
    PointInSegment (GeometricSegment P) (z x) :=
  let S := source_of_piece P
  ⟨S.param x,S.bounded x hx,(S.correct x hx).symm⟩

theorem movingGeometry_cons_zero (e : ℕ × Wire 2) (ls : List (ℕ × Wire 2))
    (h : e.2.dir=0) : movingGeometry (e::ls) = movingGeometry ls := by
  classical
  simp [movingGeometry,h]

theorem movingGeometry_cons_nonzero (e : ℕ × Wire 2) (ls : List (ℕ × Wire 2))
    (h : e.2.dir≠0) : movingGeometry (e::ls) = e::movingGeometry ls := by
  classical
  simp [movingGeometry,h]

theorem movingGeometry_nil : movingGeometry [] = [] := by rfl

theorem TaggedTrace.prefix_start {z : ℝ→V 2} {orig : ℕ→Set ℝ}
    {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) :
    prefixTagged (z a) (rawGeometry z ps) = [] := by
  classical
  induction T with
  | @single a b P id hdom =>
    let e : Wire 2 := ⟨z a,z b-z a⟩
    change prefixTagged (z a) [(id,e)] = []
    by_cases hd : e.dir=0
    · rw [prefixTagged,if_pos hd]; rfl
    · have hhit : PointInSegment e (z a) := P.point_mem_segment P.first
      rw [prefixTagged,if_neg hd,if_pos hhit]
      exact (movingGeometry_cons_zero _ [] (show z a-e.base=0 from sub_self _)).trans movingGeometry_nil
  | @cons a b c d K ps P id hdom hbc hg T ih =>
    let e : Wire 2 := ⟨z a,z b-z a⟩
    change prefixTagged (z a) ((id,e)::rawGeometry z ps) = []
    by_cases hd : e.dir=0
    · have he : z a=z b := (sub_eq_zero.mp hd).symm
      rw [prefixTagged,if_pos hd,he,hg]
      exact ih
    · have hhit : PointInSegment e (z a) := P.point_mem_segment P.first
      rw [prefixTagged,if_neg hd,if_pos hhit]
      exact (movingGeometry_cons_zero _ [] (show z a-e.base=0 from sub_self _)).trans movingGeometry_nil

/-- Suppressing zero-length records before taking a prefix by point has
the same geometric/source-ID effect as suppressing them afterwards. -/
theorem TaggedTrace.filter_prefix_all {z : ℝ→V 2} {orig : ℕ→Set ℝ}
    {a b : ℝ} {K : Set ℝ} {ps : List Piece} (T : TaggedTrace z orig a b K ps)
    (p : V 2) :
    movingGeometry (prefixAllTagged p (rawGeometry z ps)) =
      prefixTagged p (rawGeometry z ps) := by
  classical
  induction T with
  | @single a b P id hdom =>
    let e : Wire 2 := ⟨z a,z b-z a⟩
    change movingGeometry (prefixAllTagged p [(id,e)]) = prefixTagged p [(id,e)]
    by_cases hd : e.dir=0
    · rw [prefixTagged,if_pos hd]
      by_cases hh : PointInSegment e p
      · obtain ⟨t,ht,htp⟩ := hh
        have hp : p=e.base := by simpa [Wire.atParam,hd] using htp.symm
        rw [prefixAllTagged,if_pos ⟨t,ht,htp⟩]
        rw [movingGeometry_cons_zero _ [] (show p-e.base=0 from sub_eq_zero.mpr hp)]
        rfl
      · rw [prefixAllTagged,if_neg hh,movingGeometry_cons_zero _ _ hd]; rfl
    · rw [prefixTagged,if_neg hd]
      by_cases hh : PointInSegment e p
      · rw [prefixAllTagged,if_pos hh,if_pos hh]
      · rw [prefixAllTagged,if_neg hh,if_neg hh,movingGeometry_cons_nonzero _ _ hd]; rfl
  | @cons a b c d K ps P id hdom hbc hg T ih =>
    let e : Wire 2 := ⟨z a,z b-z a⟩
    change movingGeometry (prefixAllTagged p ((id,e)::rawGeometry z ps)) =
      prefixTagged p ((id,e)::rawGeometry z ps)
    by_cases hd : e.dir=0
    · rw [prefixTagged,if_pos hd]
      by_cases hh : PointInSegment e p
      · obtain ⟨t,ht,htp⟩ := hh
        have hp : p=e.base := by simpa [Wire.atParam,hd] using htp.symm
        have he : z a=z b := (sub_eq_zero.mp hd).symm
        have hc : p=z c := hp.trans (he.trans hg)
        rw [prefixAllTagged,if_pos ⟨t,ht,htp⟩,
          movingGeometry_cons_zero _ [] (show p-e.base=0 from sub_eq_zero.mpr hp)]
        rw [movingGeometry_nil,hc]
        exact T.prefix_start.symm
      · rw [prefixAllTagged,if_neg hh,movingGeometry_cons_zero _ _ hd]; exact ih
    · rw [prefixTagged,if_neg hd]
      by_cases hh : PointInSegment e p
      · rw [prefixAllTagged,if_pos hh,if_pos hh]
      · rw [prefixAllTagged,if_neg hh,if_neg hh,movingGeometry_cons_nonzero _ _ hd,ih]

/-- Crop the actual original-domain stack at the first original visit of a
state. The source-tagged raw geometry is exactly the prefix through the
first raw segment containing that state. -/
theorem TaggedTrace.prefix_geometric {z : ℝ→V 2} {orig : ℕ→Set ℝ}
    {a b : ℝ} {K : Set ℝ} {ps : List Piece} (T : TaggedTrace z orig a b K ps) :
    ∀ c ∈ K, (∀ x ∈ K, z x=z c → c≤x) →
      ∃ qs, TaggedTrace z orig a c (K ∩ Iic c) qs ∧ Crop ps qs ∧
        rawGeometry z qs = prefixAllTagged (z c) (rawGeometry z ps) := by
  classical
  induction T with
  | @single a b P id hdom =>
    intro c hc hfirst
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
    refine ⟨[Q.record id],?_,?_,?_⟩
    · rw [←hQ]; exact .single Q id hQorig
    · rw [P.record_clip_prefix id hc]; exact Crop.edge [] (P.record id) [] c
    · have hhit : PointInSegment (⟨z a,z b-z a⟩ : Wire 2) (z c) := P.point_mem_segment hc
      simp [rawGeometry,recordWire,GeoPiece.record,prefixAllTagged,hhit]
  | @cons a b c d K ps P id hdom hbc hg T ih =>
    intro r hr hfirst
    by_cases hhit : PointInSegment (⟨z a,z b-z a⟩ : Wire 2) (z r)
    · obtain ⟨t,ht,htp⟩ := hhit
      obtain ⟨x,hx,hzx⟩ := (source_of_piece P).filled t ht
      have hrx := hfirst x (Or.inl hx) (hzx.trans htp)
      have hrP : r ∈ P.domain := by
        rcases hr with h|h
        · exact h
        · have h : r=b := le_antisymm (hrx.trans (P.ordered hx).2)
            (hbc.trans (T.chain.ordered.1 h).1)
          exact h ▸ P.last
      let Q := P.clip P.first hrP (P.ordered hrP).1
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
      refine ⟨[Q.record id],?_,?_,?_⟩
      · rw [←hQ]; exact .single Q id hQorig
      · rw [P.record_clip_prefix id hrP]; exact Crop.edge [] (P.record id) ps r
      · have he : PointInSegment (⟨z a,z b-z a⟩ : Wire 2) (z r) := ⟨t,ht,htp⟩
        simp [rawGeometry,recordWire,GeoPiece.record,prefixAllTagged,he]
    · have hrP : r ∉ P.domain := fun h => hhit (P.point_mem_segment h)
      have hrK := hr.resolve_left hrP
      obtain ⟨qs,T',hcrop,hG⟩ := ih r hrK (fun x hx he => hfirst x (Or.inr hx) he)
      have he : (P.domain ∪ K) ∩ Iic r = P.domain ∪ (K ∩ Iic r) := by
        ext x
        constructor
        · rintro ⟨(hx|hx),hxr⟩
          · exact Or.inl hx
          · exact Or.inr ⟨hx,hxr⟩
        · rintro (hx|hx)
          · exact ⟨Or.inl hx,(P.ordered hx).2.trans (hbc.trans (T.chain.ordered.1 hrK).1)⟩
          · exact ⟨Or.inr hx.1,hx.2⟩
      refine ⟨P.record id::qs,?_,hcrop.cons _,?_⟩
      · rw [he]; exact .cons P id hdom hbc hg T'
      · change (id,⟨z a,z b-z a⟩)::rawGeometry z qs =
          prefixAllTagged (z r) ((id,⟨z a,z b-z a⟩)::rawGeometry z ps)
        simp [prefixAllTagged,hhit,hG]


theorem prefixTagged_moving (p : V 2) (ls : List (ℕ × Wire 2)) :
    prefixTagged p (movingGeometry ls) = prefixTagged p ls := by
  classical
  induction ls with
  | nil => rfl
  | cons e es ih =>
    by_cases he : e.2.dir = 0
    · rw [movingGeometry_cons_zero _ _ he,prefixTagged,if_pos he]
      exact ih
    · rw [movingGeometry_cons_nonzero _ _ he]
      simp only [prefixTagged,if_neg he]
      rw [ih]

theorem movingGeometry_nonzero (ls : List (ℕ × Wire 2)) :
    ∀ e ∈ movingGeometry ls, e.2.dir ≠ 0 := by
  classical
  intro e he
  exact of_decide_eq_true (List.mem_filter.mp he).2

/-- For a list of nonconstant oriented records, the first geometric
contact prefix consists of the previous records and at most one crop of
the contact record, with source labels preserved. -/
theorem prefixTagged_at_index (p : V 2) (ls : List (ℕ × Wire 2))
    (hpos : ∀ e∈ls, e.2.dir≠0)
    (i : ℕ) (hi : i<ls.length)
    (hhit : PointInSegment ls[i].2 p)
    (hbefore : ∀ j : ℕ, ∀ hj : j < i, ¬PointInSegment (ls.get ⟨j,hj.trans hi⟩).2 p) :
    prefixTagged p ls = ls.take i ++ movingGeometry [(ls[i].1,⟨ls[i].2.base,p-ls[i].2.base⟩)] := by
  classical
  induction ls generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    have hd := hpos e (by simp)
    cases i with
    | zero =>
      have he : PointInSegment e.2 p := hhit
      simp [prefixTagged,hd,he]
    | succ k =>
      have hk : k<es.length := by simpa using hi
      have h0 : ¬PointInSegment e.2 p := hbefore 0 (by omega)
      have ht := ih (fun r hr=>hpos r (by simp [hr])) k hk (by simpa using hhit)
        (fun j hj=>by simpa using hbefore (j+1) (Nat.succ_lt_succ hj))
      simp [prefixTagged,hd,h0,ht]

/-- The actual physical push has exactly the positive source-labelled
geometry given by the first-contact prefix and the incoming suffix.
Both original cut parameters come from EarliestLatest. -/
theorem TaggedTrace.push_geometric {z : ℝ→V 2}
    {orig : ℕ→Set ℝ} {a u v : ℝ} {K : Set ℝ} {ps : List Piece} {n : ℕ}
    (T : TaggedTrace z orig a u K ps) (H : Chronological n ps)
    (Q : GeoPiece z u v) (hdom : Q.domain=orig n)
    {c d : ℝ} (he : EarliestLatest z K Q.domain c d) :
    ∃ rs, TaggedTrace z orig a v (trimTrace K Q.domain c d) rs ∧
      Chronological (n+1) rs ∧
      movingGeometry (rawGeometry z rs) =
        prefixTagged (z c) (movingGeometry (rawGeometry z ps)) ++
        movingGeometry [(n,⟨z c,z v-z c⟩)] := by
  have hfirst : ∀ x ∈ K, z x=z c→c≤x :=
    fun x hx heq=>he.earliest x hx d he.new_mem (heq.trans he.state_eq)
  obtain ⟨qs,T',hcrop,hgeom⟩ := T.prefix_geometric c he.old_mem hfirst
  let R := Q.clip he.new_mem Q.last (Q.ordered he.new_mem).2
  have hcd : c ≤ d := (T.chain.ordered.1 he.old_mem).2.trans (Q.ordered he.new_mem).1
  have hr : R.domain = Q.domain ∩ Ici d := by
    ext x; constructor
    · intro hx; exact ⟨hx.1,hx.2.1⟩
    · intro hx; exact ⟨hx.1,hx.2,(Q.ordered hx.1).2⟩
  have hR : R.domain = orig n ∩ Icc d v := by
    change Q.domain ∩ Icc d v = _
    rw [hdom]
  have hT := T'.append R n hR hcd he.state_eq
  refine ⟨qs++[R.record n],?_,?_,?_⟩
  · simpa only [hr,trimTrace] using hT
  · exact H.push hcrop _ _ _
  · simp only [rawGeometry,List.map_append,movingGeometry_append]
    change movingGeometry (rawGeometry z qs) ++ movingGeometry [(n,⟨z d,z v-z d⟩)] = _
    rw [hgeom,T.filter_prefix_all,prefixTagged_moving,he.state_eq]
    rfl

/-- Match a specific selected positive geometric contact, already certified
lexicographically first by the finite contact decoder. This equality
includes the primitive source IDs (not merely the unlabelled arc). -/
theorem TaggedTrace.push_snap_at_index {z : ℝ→V 2}
    {orig : ℕ→Set ℝ} {a u v : ℝ} {K : Set ℝ} {ps : List Piece} {n : ℕ}
    (T : TaggedTrace z orig a u K ps) (H : Chronological n ps)
    (Q : GeoPiece z u v) (hdom : Q.domain=orig n)
    {c d : ℝ} (he : EarliestLatest z K Q.domain c d)
    (i : ℕ) (hi : i<(movingGeometry (rawGeometry z ps)).length)
    (hhit : PointInSegment (movingGeometry (rawGeometry z ps))[i].2 (z c))
    (hbefore : ∀ j : ℕ, ∀ hj : j < i,
      ¬PointInSegment ((movingGeometry (rawGeometry z ps)).get ⟨j,hj.trans hi⟩).2 (z c)) :
    ∃ rs, TaggedTrace z orig a v (trimTrace K Q.domain c d) rs ∧
      Chronological (n+1) rs ∧
      movingGeometry (rawGeometry z rs) =
        (movingGeometry (rawGeometry z ps)).take i ++
        movingGeometry [((movingGeometry (rawGeometry z ps))[i].1,
          ⟨(movingGeometry (rawGeometry z ps))[i].2.base,
             z c-(movingGeometry (rawGeometry z ps))[i].2.base⟩)] ++
        movingGeometry [(n,⟨z c,z v-z c⟩)] := by
  obtain ⟨rs,R,hr,hgeom⟩ := T.push_geometric H Q hdom he
  refine ⟨rs,R,hr,?_⟩
  rw [hgeom,prefixTagged_at_index (z c) _ (movingGeometry_nonzero _) i hi hhit hbefore]


end CWL
#print axioms CWL.TaggedTrace.prefix_start
#print axioms CWL.TaggedTrace.filter_prefix_all
#print axioms CWL.TaggedTrace.prefix_geometric

#print axioms CWL.prefixTagged_at_index
#print axioms CWL.TaggedTrace.push_snap_at_index
