import CWL.TaggedReplay
import CWL.TaggedView

/-! Reading a finite tagged stack update gives exactly its numerical
old-prefix/new-suffix stack geometry, not merely the same contact point. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n : ℕ}
variable {old : Fin m→PWire σ} {new : Fin n→PWire σ}
variable {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}

def numericalEdge (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    (e : TaggedEdge m n) : Wire 2 := (decodeEdge P W u e).seg

def numericalStack (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    (xs : List (TaggedEdge m n)) : List (Wire 2) := xs.map (numericalEdge P W u)

/-- An oriented segment is determined by its actual start and stop states. -/
theorem wire_endpoints_ext {e f : Wire 2}
    (h0 : e.atParam 0=f.atParam 0) (h1 : e.atParam 1=f.atParam 1) : e=f := by
  have hb : e.base=f.base := by simpa [Wire.atParam] using h0
  have hd : e.dir=f.dir := by simpa [Wire.atParam,hb] using h1
  cases e; cases f; simp_all

theorem numericalEdge_endpoints {P : SiteMap σ m n} {W : Fin n→PWire σ} {u} {e}
    (h : Ready P W u e) :
    numericalEdge P W u e = ⟨(P e.a).value u,(P e.b).value u-(P e.a).value u⟩ := by
  apply wire_endpoints_ext
  · simpa [numericalEdge,Wire.atParam] using ready_start h
  · simpa [numericalEdge,Wire.atParam,sub_add_cancel] using ready_stop h

theorem numerical_keepPositive {P : SiteMap σ m n} {W : Fin n→PWire σ} {u} {e}
    (h : Ready P W u e) :
    numericalStack P W u (keepPositive P u e) =
      keepNonconstant [numericalEdge P W u e] := by
  classical
  by_cases H : (P e.a).value u = (P e.b).value u
  · simp [numericalStack,keepPositive,H,keepNonconstant,numericalEdge_endpoints h]
  · simp [numericalStack,keepPositive,H,keepNonconstant,numericalEdge_endpoints h,sub_eq_zero,ne_comm]

theorem numericalStack_take (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    (xs : List (TaggedEdge m n)) (i : ℕ) :
    numericalStack P W u (xs.take i) = (numericalStack P W u xs).take i := by
  simp [numericalStack,List.map_take]

theorem numericalStack_get (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    (xs : List (TaggedEdge m n)) (i : Fin xs.length) :
    numericalEdge P W u (xs.get i) =
      (numericalStack P W u xs).get ⟨i.val,by simpa [numericalStack] using i.isLt⟩ := by
  simp [numericalStack]

def labeledNumericalStack (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    (xs : List (TaggedEdge m n)) : List (ℕ × Wire 2) :=
  xs.map fun e => (e.origin,numericalEdge P W u e)

theorem labeledNumericalStack_snd (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    (xs : List (TaggedEdge m n)) :
    (labeledNumericalStack P W u xs).map Prod.snd = numericalStack P W u xs := by
  simp [labeledNumericalStack,numericalStack,List.map_map,Function.comp_def]

theorem labeled_keepPositive {P : SiteMap σ m n} {W : Fin n→PWire σ} {u} {e}
    (h : Ready P W u e) :
    labeledNumericalStack P W u (keepPositive P u e) =
      movingGeometry [(e.origin,numericalEdge P W u e)] := by
  classical
  by_cases H : (P e.a).value u = (P e.b).value u
  · simp [labeledNumericalStack,keepPositive,H,movingGeometry,numericalEdge_endpoints h]
  · simp [labeledNumericalStack,keepPositive,H,movingGeometry,numericalEdge_endpoints h,sub_eq_zero,ne_comm]

theorem labeledNumericalStack_take (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    (xs : List (TaggedEdge m n)) (i : ℕ) :
    labeledNumericalStack P W u (xs.take i) = (labeledNumericalStack P W u xs).take i := by
  simp [labeledNumericalStack,List.map_take]

/-- No-contact update reads as a literal append followed by suppressing
the single new point-degenerate footprint. -/
theorem decodeSnap_labeled_none (u : σ→ℝ) (xs : List (TaggedEdge m n)) (z : TaggedEdge m n)
    (hnew : Ready (HistAt old new rows ends) new u z)
    (h : (TagBook u (HistAt old new rows ends) new xs.get z).choose = none) :
    labeledNumericalStack (HistAt old new rows ends) new u (snapPush old new rows ends u xs z) =
      labeledNumericalStack (HistAt old new rows ends) new u xs ++
        movingGeometry [(z.origin,numericalEdge (HistAt old new rows ends) new u z)] := by
  unfold snapPush
  dsimp only
  rw [h]
  have H := labeled_keepPositive hnew
  simp only [labeledNumericalStack,List.map_append] at H ⊢
  rw [H]

/-- Contact update reads exactly the geometric clipping of the old edge
and incoming edge at the selected real point, with the chosen chronological
prefix. The resulting wire list can be compared directly with the true
positive footprint of an original-input trace. -/
theorem decodeSnap_labeled_some (u : σ→ℝ) (xs : List (TaggedEdge m n)) (z : TaggedEdge m n)
    (ok : ∀ e ∈ xs, Ready (HistAt old new rows ends) new u e)
    (hnew : Ready (HistAt old new rows ends) new u z)
    {i : Fin xs.length} {c : ContactID xs.length}
    (hchoose : (TagBook u (HistAt old new rows ends) new xs.get z).choose = some (i,c)) :
    let P := HistAt old new rows ends
    let A := fun j => decodeEdge P new u (xs.get j)
    let f := decodeEdge P new u z
    let p := pointAt A f c
    labeledNumericalStack P new u (snapPush old new rows ends u xs z) =
      (labeledNumericalStack P new u xs).take i.val ++
        movingGeometry [((xs.get i).origin,⟨(A i).seg.base,p-(A i).seg.base⟩)] ++
        movingGeometry [(z.origin,⟨p,f.seg.atParam 1-p⟩)] := by
  classical
  dsimp only
  let P := HistAt old new rows ends
  let A := fun j => decodeEdge P new u (xs.get j)
  let f := decodeEdge P new u z
  let p := pointAt A f c
  let q := winnerSite xs.get z c
  have hAll : ∀ k, Ready P new u (selectTag xs.get z k) := by
    intro k
    cases k with
    | none => exact hnew
    | some j => exact ok _ (List.get_mem ..)
  have hReady := chosen_site_ready xs.get z hAll (i,c) hchoose
  have hWin := (PushBits.choose_wins hchoose).1
  change decide (validToken A f c ∧ hitTest (A i).seg p ∧ hitTest f.seg p) = true at hWin
  obtain ⟨hValid,_,_⟩ := of_decide_eq_true hWin
  have hSite := (valid_site_of_token xs.get z hAll c hValid).2
  have hOld := ok _ (List.get_mem xs i)
  have hCropOld : Ready P new u {(xs.get i) with b:=q} := ⟨hOld.1,hReady.1⟩
  have hCropNew : Ready P new u {z with a:=q} := ⟨hReady.2,hnew.2⟩
  have hnumOld : numericalEdge P new u {(xs.get i) with b:=q} =
      ⟨(A i).seg.base,p-(A i).seg.base⟩ := by
    rw [numericalEdge_endpoints hCropOld]
    change (⟨(P (xs.get i).a).value u,(P q).value u-(P (xs.get i).a).value u⟩ : Wire 2) = _
    rw [hSite,←ready_start hOld]
    simp [Wire.atParam,A,p,f,P]
  have hnumNew : numericalEdge P new u {z with a:=q} =
      ⟨p,f.seg.atParam 1-p⟩ := by
    rw [numericalEdge_endpoints hCropNew]
    change (⟨(P q).value u,(P z.b).value u-(P q).value u⟩ : Wire 2) = _
    rw [hSite,←ready_stop hnew]
  unfold snapPush
  dsimp only
  rw [hchoose]
  change labeledNumericalStack P new u
      (xs.take i.val ++ keepPositive P u {(xs.get i) with b:=q} ++ keepPositive P u {z with a:=q}) = _
  rw [show labeledNumericalStack P new u
      (xs.take i.val ++ keepPositive P u {(xs.get i) with b:=q} ++ keepPositive P u {z with a:=q}) =
      labeledNumericalStack P new u (xs.take i.val) ++ labeledNumericalStack P new u (keepPositive P u {(xs.get i) with b:=q}) ++
        labeledNumericalStack P new u (keepPositive P u {z with a:=q}) by simp [labeledNumericalStack,List.map_append]]
  rw [labeledNumericalStack_take,labeled_keepPositive hCropOld,labeled_keepPositive hCropNew,hnumOld,hnumNew]

theorem decodeSnap_labeled_empty (u : σ→ℝ) (z : TaggedEdge m n)
    (hnew : Ready (HistAt old new rows ends) new u z) :
    labeledNumericalStack (HistAt old new rows ends) new u (snapPush old new rows ends u [] z) =
      movingGeometry [(z.origin,numericalEdge (HistAt old new rows ends) new u z)] := by
  have hn : (TagBook u (HistAt old new rows ends) new ([] : List (TaggedEdge m n)).get z).choose=none := by
    cases h : (TagBook u (HistAt old new rows ends) new ([] : List (TaggedEdge m n)).get z).choose with
    | none => rfl
    | some v => exact Fin.elim0 v.1
  simpa [labeledNumericalStack] using decodeSnap_labeled_none u [] z hnew hn

#print axioms decodeSnap_labeled_none
#print axioms decodeSnap_labeled_some
#print axioms decodeSnap_labeled_empty
end CWL.Geometry
