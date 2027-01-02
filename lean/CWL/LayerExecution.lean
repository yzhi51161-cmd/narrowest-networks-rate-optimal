import CWL.OriginRenaming
import CWL.DecodeSnap
import CWL.TaggedChronicleReplay
import CWL.ExactInputs

/-! Explicit conversion between chronological primitive ordinals and the
(actual old-edge identifier, actual two gate trits) source. -/
noncomputable section
namespace CWL.Geometry
open CW4
variable {σ : Type*} {m n : ℕ}

def numberTags (N : ℕ) (input : List (TaggedEdge m n)) : List (TaggedEdge m n) :=
  List.ofFn fun j : Fin input.length => {(input.get j) with origin:=N+j.val}

@[simp] theorem numberTags_length (N : ℕ) (input : List (TaggedEdge m n)) :
    (numberTags N input).length=input.length := by simp [numberTags]

theorem numberTags_get (N : ℕ) (input : List (TaggedEdge m n)) (j : ℕ)
    (hj : j < (numberTags N input).length) :
    (numberTags N input).get ⟨j,hj⟩ =
      {(input.get ⟨j,by simpa using hj⟩) with origin:=N+j} := by
  simp [numberTags,List.get_eq_getElem]

def visitOrigin (N : ℕ) (input : List (TaggedEdge m n)) (k : ℕ) : ℕ :=
  (input[k-N]?.map TaggedEdge.origin).getD 0

@[simp] theorem visitOrigin_at (N : ℕ) (input : List (TaggedEdge m n))
    (j : ℕ) (hj : j < input.length) :
    visitOrigin N input (N+j) = (input.get ⟨j,hj⟩).origin := by
  simp [visitOrigin,List.getElem?_eq_getElem hj,List.get_eq_getElem]

theorem numbered_rename (N : ℕ) (input : List (TaggedEdge m n)) :
    (numberTags N input).map (reId (visitOrigin N input)) = input := by
  apply List.ext_getElem
  · simp
  · intro j hl hr
    have hh : j < (numberTags N input).length := by simpa using hr
    rw [List.getElem_map]
    change reId _ ((numberTags N input).get ⟨j,hh⟩) = input.get ⟨j,hr⟩
    rw [numberTags_get]
    simp [reId,visitOrigin_at N input j hr]

theorem forall₂_numberTags {A : Type*} (R : A → TaggedEdge m n → Prop)
    (hR : ∀ a e k, R a e → R a {e with origin:=k}) {as : List A}
    {input : List (TaggedEdge m n)} (hall : List.Forall₂ R as input) (N : ℕ) :
    List.Forall₂ R as (numberTags N input) := by
  apply List.forall₂_of_length_eq_of_get
  · simpa using hall.length_eq
  · intro j ha he
    rw [numberTags_get]
    exact hR _ _ _ (hall.get ha (by simpa using he))

theorem labeled_rename (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    (f : ℕ→ℕ) (xs : List (TaggedEdge m n)) :
    labeledNumericalStack P W u (xs.map (reId f)) =
      (labeledNumericalStack P W u xs).map (fun x=> (f x.1,x.2)) := by
  simp only [labeledNumericalStack,List.map_map]
  rfl

#print axioms numbered_rename
#print axioms forall₂_numberTags
#print axioms labeled_rename
end CWL.Geometry

/-! The polynomial program replays the actual source-labelled sequence of
loop-free retained pieces. Chronology is recorded by integer visit
ordinals, and translated *after* the geometric erasure, so gate-mask
identifiers are never required to be in increasing numerical order. -/
noncomputable section
namespace CWL
open CW4 Set Geometry
variable {σ : Type*} {m n : ℕ}
variable {old : Fin m→PWire σ} {new : Fin n→PWire σ}
variable {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}

theorem PushChronicle.replayProgramCells (u : σ→ℝ)
    {z : ℝ→V 2} {a b s : ℝ} {K D : Set ℝ} {vs : List (GeoVisit z)}
    (V : PushChronicle z a K vs b D)
    {N : ℕ} {ps : List Piece} {orig : ℕ→Set ℝ}
    (T : TaggedTrace z orig s a K ps) (H : Chronological N ps) (hn : NoReturn z K)
    (input : List (TaggedEdge m n)) (start : movingGeometry (rawGeometry z ps)=[])
    (visits : List.Forall₂ (fun visit tag => Ready (HistAt old new rows ends) new u tag ∧
      numericalEdge (HistAt old new rows ends) new u tag=GeometricSegment visit.piece) vs input)
    (hdom : ∀ j (hj : j < vs.length), orig (N+j)=(vs.get ⟨j,hj⟩).piece.domain) :
    ∃ rs : List Piece, TaggedTrace z orig s b D rs ∧ Chronological (N+vs.length) rs ∧
      NoReturn z D ∧
      labeledNumericalStack (HistAt old new rows ends) new u
        (input.foldl (snapPush old new rows ends u) []) =
      (movingGeometry (rawGeometry z rs)).map (fun p=> (visitOrigin N input p.1,p.2)) := by
  let r (v : GeoVisit z) (tag : TaggedEdge m n) :=
    Ready (HistAt old new rows ends) new u tag ∧
    numericalEdge (HistAt old new rows ends) new u tag=GeometricSegment v.piece
  have hall : List.Forall₂ r vs (numberTags N input) :=
    forall₂_numberTags r (by intro v e k h; exact h) visits N
  obtain ⟨rs,hT,hCh,hNo,hEq⟩ := V.replayTaggedSnap (old:=old) (new:=new) (rows:=rows)
    (ends:=ends) u T H hn [] (numberTags N input) (by simp) (by simp [start,labeledNumericalStack])
    hall hdom (by intro j hj; rw [numberTags_get])
  refine ⟨rs,hT,hCh,hNo,?_⟩
  let f := visitOrigin N input
  have hr := replay_rename old new rows ends u f [] (numberTags N input)
  rw [show (numberTags N input).map (reId f)=input from numbered_rename N input,
      List.map_nil] at hr
  rw [hr,labeled_rename,hEq]

#print axioms PushChronicle.replayProgramCells
end CWL

/-! From the actual maximal-edge pieces mapped to prescribed gate cells,
run the true stack, with the finite decoder's exact labelled result and
a bound on the number of discarded input intervals. -/
noncomputable section
namespace CWL
open Set CW4 Geometry
variable {σ : Type*} {m n : ℕ}
variable {old : Fin m→PWire σ} {new : Fin n→PWire σ}
variable {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}

def prescribedOrigins {z : ℝ→V 2} {H : Set ℝ} (a : ℝ)
    (xs : List (PrescribedInput z H)) : ℕ→Set ℝ
  | 0 => {a}
  | j+1 => ((xs[j]?).map (fun P=>P.piece.domain)).getD ∅

theorem prescribedOrigins_at {z : ℝ→V 2} {H : Set ℝ} (a : ℝ)
    (xs : List (PrescribedInput z H)) (j : ℕ) (hj : j<xs.length) :
    prescribedOrigins a xs (1+j)=(xs.get ⟨j,hj⟩).piece.domain := by
  rw [Nat.add_comm]
  simp [prescribedOrigins,List.getElem?_eq_getElem hj,List.get_eq_getElem]

theorem ExactInputs.runProgram (u : σ→ℝ)
    {z : ℝ→V 2} {H K : Set ℝ} {a b : ℝ} {xs : List (PrescribedInput z H)}
    (X : ExactInputs z H a b K xs) (hz : Continuous z)
    (input : List (TaggedEdge m n))
    (hxl : List.Forall₂ (fun P tag => Ready (HistAt old new rows ends) new u tag ∧
      numericalEdge (HistAt old new rows ends) new u tag=GeometricSegment P.piece) xs input) :
    ∃ (T : TraceStack z H a b) (rs : List Piece),
      T.original=K ∧ T.spans.length=input.length ∧
      TaggedTrace z (prescribedOrigins a xs) a b T.domain rs ∧
      Chronological (1+input.length) rs ∧ NoReturn z T.domain ∧
      labeledNumericalStack (HistAt old new rows ends) new u
        (input.foldl (snapPush old new rows ends u) []) =
      (movingGeometry (rawGeometry z rs)).map (fun p=> (visitOrigin 1 input p.1,p.2)) := by
  obtain ⟨T,q,vs,hOr,hNs,_,_,V,hVs⟩ := X.run hz
  let P := GeoPiece.point z a
  let ids := prescribedOrigins a xs
  have hbase : TaggedTrace z ids a a {a} [P.record 0] := by
    apply TaggedTrace.single P 0
    change ({a} : Set ℝ) = {a} ∩ Icc a a
    simp
  have hCh : Chronological 1 [P.record 0] :=
    Chronological.push .nil (Crop.vertex [] []) a a le_rfl
  have hNo : NoReturn z {a} := P.simple
  have hzero : movingGeometry (rawGeometry z [P.record 0])=[] := by
    classical
    simp [movingGeometry,rawGeometry,recordWire,GeoPiece.record,P]
  have hI (j : ℕ) (hj : j<vs.length) :
      ids (1+j)=(vs.get ⟨j,hj⟩).piece.domain := by
    have hx : j<xs.length := hVs.length_eq.symm ▸ hj
    rw [show ids (1+j)=_ from prescribedOrigins_at a xs j hx]
    exact (hVs.get hx hj).2.2.symm
  have hall : List.Forall₂ (fun V tag => Ready (HistAt old new rows ends) new u tag ∧
      numericalEdge (HistAt old new rows ends) new u tag=GeometricSegment V.piece) vs input := by
    apply List.forall₂_of_length_eq_of_get (hVs.length_eq.symm.trans hxl.length_eq)
    intro j hv ht
    have hj : j<xs.length := hVs.length_eq.symm ▸ hv
    obtain ⟨hp,he⟩ := hxl.get hj ht
    obtain ⟨h₁,h₂,_⟩ := hVs.get hj hv
    refine ⟨hp,he.trans ?_⟩
    simp only [GeometricSegment,h₁,h₂]
  obtain ⟨rs,hTag,hChron,hRet,hNum⟩ := V.replayProgramCells
    (old:=old) (new:=new) (rows:=rows) (ends:=ends) u
    hbase hCh hNo input hzero hall hI
  refine ⟨T,rs,hOr,hNs.trans hxl.length_eq,hTag,?_,hRet,hNum⟩
  simpa only [←hxl.length_eq,hVs.length_eq] using hChron

#print axioms ExactInputs.runProgram
end CWL
