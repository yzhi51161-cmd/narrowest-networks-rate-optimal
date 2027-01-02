import CWL.DecodeSnap
import CWL.PushChronicle
import CWL.ExactChainView
import CWL.EmptyPositiveStack

/-! Exact source-labelled physical replay of chronological trim events by
the finite polynomial tag stack. A linked gate-seed construction supplies
the explicit actual-visit-to-tag relation. -/
noncomputable section
namespace CWL
open CW4 Set Geometry
variable {σ : Type*} {m n : ℕ}
variable {old : Fin m→PWire σ} {new : Fin n→PWire σ}
variable {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}

theorem movingGeometry_snd (xs : List (ℕ × Wire 2)) :
    (movingGeometry xs).map Prod.snd = keepNonconstant (xs.map Prod.snd) := by
  classical
  simp [movingGeometry,keepNonconstant,List.filter_map,Function.comp_def]

private theorem numeric_length_eq
    (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    {xs : List (TaggedEdge m n)} {ls : List (ℕ × Wire 2)}
    (h : labeledNumericalStack P W u xs = ls) : xs.length = ls.length := by
  simpa [labeledNumericalStack] using congrArg List.length h

private theorem numeric_pair_eq (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    {xs : List (TaggedEdge m n)} {ls : List (ℕ × Wire 2)}
    (h : labeledNumericalStack P W u xs = ls) (i : Fin xs.length) :
    ((xs.get i).origin,numericalEdge P W u (xs.get i)) =
      ls.get (Fin.cast (numeric_length_eq P W u h) i) := by
  have hi : i.val < (labeledNumericalStack P W u xs).length := by simpa [labeledNumericalStack] using i.isLt
  have H := getElem_congr_coll (i := i.val) (w := hi) h
  simpa [labeledNumericalStack] using H

/-- Numerical stack equality includes the chronological primitive owner
IDs and all clipped original-domain occurrences. -/
theorem actual_tagged_push (u : σ→ℝ)
    {z : ℝ→V 2} {a : ℝ} {K : Set ℝ} {ps : List Piece} {orig : ℕ→Set ℝ} {N : ℕ}
    (V : GeoVisit z) (T : TaggedTrace z orig a V.first K ps) (H : Chronological N ps)
    (hn : NoReturn z K) (hc : EarliestLatest z K V.piece.domain V.oldCut V.newCut)
    (hdom : V.piece.domain=orig N)
    (xs : List (TaggedEdge m n)) (tag : TaggedEdge m n)
    (ok : ∀ e ∈ xs, Ready (HistAt old new rows ends) new u e)
    (hz : Ready (HistAt old new rows ends) new u tag)
    (hEq : labeledNumericalStack (HistAt old new rows ends) new u xs=movingGeometry (rawGeometry z ps))
    (hNew : numericalEdge (HistAt old new rows ends) new u tag=GeometricSegment V.piece)
    (hOrig : tag.origin=N) :
    ∃ rs : List Piece,
      TaggedTrace z orig a V.last (trimTrace K V.piece.domain V.oldCut V.newCut) rs ∧
      Chronological (N+1) rs ∧ NoReturn z (trimTrace K V.piece.domain V.oldCut V.newCut) ∧
      labeledNumericalStack (HistAt old new rows ends) new u (snapPush old new rows ends u xs tag) =
        movingGeometry (rawGeometry z rs) := by
  let P := HistAt old new rows ends
  let ls := (rawGeometry z ps).map Prod.snd
  let mov := movingGeometry (rawGeometry z ps)
  have hcd : V.oldCut ≤ V.newCut :=
    (T.chain.ordered.1 hc.old_mem).2.trans (V.piece.ordered hc.new_mem).1
  have hNo : NoReturn z (trimTrace K V.piece.domain V.oldCut V.newCut) :=
    trim_noReturn hcd hn V.piece.simple (fun _ hx _ hy h =>
      trim_cross hc.state_eq hc.earliest hc.latest hx hy h)
  have TL : GeoTraceList z a V.first K ls := T.toGeoTraceList
  have hm : mov.map Prod.snd = keepNonconstant ls := movingGeometry_snd _
  have hu : numericalStack P new u xs=keepNonconstant ls := by
    rw [←labeledNumericalStack_snd, hEq]
    exact hm
  by_cases hempty : xs=[]
  · subst xs
    have hm0 : mov=[] := by simpa [labeledNumericalStack] using hEq.symm
    have hkeep : keepNonconstant ls=[] := by rw [←hm,hm0]; rfl
    obtain ⟨hcut,hend⟩ := empty_positive_contact TL hkeep V.piece hc
    have hpoint : z V.oldCut=z V.first := hc.state_eq.trans hend
    obtain ⟨rs,hT,hCh,hGeo⟩ := T.push_geometric H V.piece hdom hc
    refine ⟨rs,hT,hCh,hNo,?_⟩
    have hm0' : movingGeometry (rawGeometry z ps)=[] := hm0
    rw [decodeSnap_labeled_empty u tag hz,hNew,hOrig,hGeo,hm0']
    simp [prefixTagged,GeometricSegment,hpoint]
  · have hlen : xs.length = mov.length := numeric_length_eq P new u hEq
    have hlen' : xs.length=(keepNonconstant ls).length := by
      rw [hlen,←hm,List.length_map]
    have hne : z a ≠ z V.first := by
      intro h
      have H := TL.all_constant_filter (fun x hx => hn TL.chain.ordered.2.1 TL.chain.ordered.2.2 hx
        (TL.chain.ordered.1 hx).1 (TL.chain.ordered.1 hx).2 h)
      exact hempty (List.length_eq_zero_iff.mp (by rw [hlen',H]; rfl))
    obtain ⟨U,hU⟩ := (TL.suppress_constants hn hne).exactView
    have hPair (i : Fin xs.length) :
        ((xs.get i).origin,(decodeEdge P new u (xs.get i)).seg)=mov.get (Fin.cast hlen i) :=
      numeric_pair_eq P new u hEq i
    have hWire (i : Fin xs.length) :
        (decodeEdge P new u (xs.get i)).seg=(keepNonconstant ls).get (Fin.cast hlen' i) := by
      have h := congrArg Prod.snd (hPair i)
      have h' : (mov.get (Fin.cast hlen i)).2=(keepNonconstant ls).get (Fin.cast hlen' i) := by
        have hi : i.val < (mov.map Prod.snd).length := by simpa [hm] using (Fin.cast hlen' i).isLt
        have hh := getElem_congr_coll (i:=i.val) (w:=hi) hm
        simpa using hh
      exact h.trans h'
    obtain ⟨i,hi⟩ := U.cover V.first TL.chain.ordered.2.2
    let s := (U.source i).param V.first
    let t := (source_of_piece V.piece).param V.first
    have hhit : SegmentHit ((keepNonconstant ls).get i) (GeometricSegment V.piece) s t := by
      rw [←hU i]
      refine ⟨(U.source i).bounded V.first hi,(source_of_piece V.piece).bounded V.first V.piece.first,?_⟩
      exact ((U.source i).correct V.first hi).symm.trans
        ((source_of_piece V.piece).correct V.first V.piece.first)
    have hWire' (i : Fin (keepNonconstant ls).length) :
        (decodeEdge P new u (xs.get (Fin.cast hlen'.symm i))).seg=(keepNonconstant ls).get i := by
      simpa using hWire (Fin.cast hlen'.symm i)
    have hex : ∃ i s t, SegmentHit (decodeEdge P new u (xs.get i)).seg (decodeEdge P new u tag).seg s t := by
      refine ⟨Fin.cast hlen'.symm i,s,t,?_⟩
      simpa only [hWire',show (decodeEdge P new u tag).seg=GeometricSegment V.piece from hNew] using hhit
    obtain ⟨q,s',t',hchoose,hHit,hFirst,hPoint,hIndex⟩ :=
      chosen_is_real_first (fun i => decodeEdge P new u (xs.get i)) (decodeEdge P new u tag) hex
    let k := Fin.cast hlen' q.1
    have hHit' : SegmentHit ((keepNonconstant ls).get k) (GeometricSegment V.piece) s' t' := by
      simpa only [k,hWire,show (decodeEdge P new u tag).seg=GeometricSegment V.piece from hNew] using hHit
    have hFirst' : Earliest ((keepNonconstant ls).get k) (GeometricSegment V.piece) s' := by
      simpa only [k,hWire,show (decodeEdge P new u tag).seg=GeometricSegment V.piece from hNew] using hFirst
    have hIndex' : ∀ j r s, SegmentHit ((keepNonconstant ls).get j) (GeometricSegment V.piece) r s → k ≤ j := by
      intro j r s hs
      have hh : SegmentHit (decodeEdge P new u (xs.get (Fin.cast hlen'.symm j))).seg
          (decodeEdge P new u tag).seg r s := by
        simpa only [hWire',show (decodeEdge P new u tag).seg=GeometricSegment V.piece from hNew] using hs
      exact hIndex (Fin.cast hlen'.symm j) r s hh
    obtain ⟨hOldPoint,hNewPoint⟩ := first_positive_contact_matches TL hn hne _ (source_of_piece V.piece)
      hc hHit' hFirst' hIndex'
    have hpTag : pointAt (fun i => decodeEdge P new u (xs.get i)) (decodeEdge P new u tag) q.2=z V.oldCut := by
      rw [hPoint,hWire]
      exact hOldPoint.symm
    have hMov : q.1.val < mov.length := by rw [←hlen]; exact q.1.isLt
    have hWireOld : (decodeEdge P new u (xs.get q.1)).seg=(mov.get ⟨q.1.val,hMov⟩).2 :=
      congrArg Prod.snd (hPair q.1)
    have hIDOld : (xs.get q.1).origin=(mov.get ⟨q.1.val,hMov⟩).1 :=
      congrArg Prod.fst (hPair q.1)
    have hhitOld : PointInSegment (mov.get ⟨q.1.val,hMov⟩).2 (z V.oldCut) := by
      refine ⟨s',hHit.1,?_⟩
      rw [←hWireOld,←hPoint,hpTag]
    have hbefore : ∀ j : ℕ, ∀ hj : j < q.1.val,
      ¬ PointInSegment (mov.get ⟨j,hj.trans hMov⟩).2 (z V.oldCut) := by
      intro j hj
      rintro ⟨r,hr,he⟩
      let j' : Fin xs.length := ⟨j,hj.trans q.1.isLt⟩
      have hWj : (decodeEdge P new u (xs.get j')).seg=(mov.get ⟨j,hj.trans hMov⟩).2 :=
        congrArg Prod.snd (hPair j')
      have hnewPt : (decodeEdge P new u tag).seg.atParam t'=z V.oldCut := by
        rw [show (decodeEdge P new u tag).seg=GeometricSegment V.piece from hNew,←hNewPoint,hc.state_eq]
      have hit : SegmentHit (decodeEdge P new u (xs.get j')).seg (decodeEdge P new u tag).seg r t' :=
        ⟨hr,hHit.2.1,by rw [hWj,he,hnewPt]⟩
      exact (not_le_of_gt (show j' < q.1 from hj)) (hIndex j' r t' hit)
    obtain ⟨rs,hT,hCh,hGeo⟩ := T.push_snap_at_index H V.piece hdom hc q.1.val hMov hhitOld hbefore
    have hDec := decodeSnap_labeled_some u xs tag ok hz hchoose
    dsimp only at hDec
    change labeledNumericalStack P new u (snapPush old new rows ends u xs tag) = _ at hDec
    have hEnd : (decodeEdge P new u tag).seg.atParam 1=z V.last := by
      rw [show (decodeEdge P new u tag).seg=GeometricSegment V.piece from hNew]
      simp [GeometricSegment,Wire.atParam]
    rw [hEq,hpTag,hIDOld,hWireOld,hOrig,hEnd] at hDec
    exact ⟨rs,hT,hCh,hNo,hDec.trans hGeo.symm⟩

/-- Linked full-layer same-stack replay. Every given finite tag is explicitly
associated to the corresponding real visited source, including original
source ID. Both geometry and source ownership survive the whole fold. -/
theorem PushChronicle.replayTaggedSnap (u : σ→ℝ)
    {z : ℝ→V 2} {a b : ℝ} {K D : Set ℝ} {vs : List (GeoVisit z)}
    (V : PushChronicle z a K vs b D) :
    ∀ {s : ℝ} {N : ℕ} {ps : List Piece} {orig : ℕ→Set ℝ}
      (T : TaggedTrace z orig s a K ps) (H : Chronological N ps) (hn : NoReturn z K)
      (xs input : List (TaggedEdge m n)),
      (∀ e ∈ xs, Ready (HistAt old new rows ends) new u e) →
      labeledNumericalStack (HistAt old new rows ends) new u xs=movingGeometry (rawGeometry z ps) →
      List.Forall₂ (fun visit tag => Ready (HistAt old new rows ends) new u tag ∧
        numericalEdge (HistAt old new rows ends) new u tag=GeometricSegment visit.piece) vs input →
      (∀ j (hj : j < vs.length), orig (N+j)=(vs.get ⟨j,hj⟩).piece.domain) →
      (∀ j (hj : j < input.length), (input.get ⟨j,hj⟩).origin=N+j) →
      ∃ rs : List Piece, TaggedTrace z orig s b D rs ∧ Chronological (N+vs.length) rs ∧ NoReturn z D ∧
        labeledNumericalStack (HistAt old new rows ends) new u
          (input.foldl (snapPush old new rows ends u) xs)=movingGeometry (rawGeometry z rs) := by
  induction V with
  | nil a K =>
    intro s N ps orig T H hn xs input ok he hall ho hids
    cases hall
    exact ⟨ps,T,by simpa using H,hn,he⟩
  | @cons K K' b vs visit hc Tail ih =>
    intro s N ps orig T H hn xs input ok he hall ho hids
    cases hall with
    | @cons v tag vs tags htag htail =>
      have hdom : visit.piece.domain=orig N :=
        (by simpa using ho 0 (by simp) : orig N=visit.piece.domain).symm
      have hOr : tag.origin=N := by simpa using hids 0 (by simp)
      obtain ⟨rs,hT,hCh,hNo,hEq⟩ := actual_tagged_push u visit T H hn hc hdom xs tag ok htag.1 he htag.2 hOr
      have htaildom (j : ℕ) (hj : j < vs.length) :
          orig ((N+1)+j)=(vs.get ⟨j,hj⟩).piece.domain := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ho (j+1) (by simp; omega)
      have htailid (j : ℕ) (hj : j < tags.length) :
          (tags.get ⟨j,hj⟩).origin=(N+1)+j := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hids (j+1) (by simp; omega)
      obtain ⟨out,hOut,hChron,hSimple,hMatch⟩ := ih hT hCh hNo _ _
        (snapPush_ready xs tag ok htag.1) hEq htail htaildom htailid
      exact ⟨out,hOut,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hChron,hSimple,hMatch⟩

#print axioms actual_tagged_push
#print axioms PushChronicle.replayTaggedSnap
end CWL
