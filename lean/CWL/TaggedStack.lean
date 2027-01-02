import CWL.StagePush

/-! A discrete stack entry stores two tokens and a canonical carrier ID.
All geometry used on replay is freshly read from the fixed stage catalogue.
In particular, a newly cropped endpoint is represented by a catalogue index
rather than an iterated rational expression. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n : ℕ}
variable {old : Fin m→PWire σ} {new : Fin n→PWire σ}
variable {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}

structure TaggedEdge (m n : ℕ) where
  carrier : Fin n
  a : HistPointID m n
  b : HistPointID m n
  origin : ℕ

abbrev SiteMap (σ : Type*) (m n : ℕ) := HistPointID m n → HomPoint σ

def wireParam (e : Wire 2) (x : V 2) :=
  let j := orderAxis e
  (x j-e.base j)/e.dir j

theorem wireParam_recovers {e : Wire 2} {x : V 2} (h : ∃ t, e.atParam t=x) :
    e.atParam (wireParam e x) = x := by
  obtain ⟨t,rfl⟩ := h
  by_cases hd : e.dir=0
  · simp [Wire.atParam,hd]
  · have hn := orderAxis_nonzero e hd
    have he : wireParam e (e.atParam t) = t := by simp [wireParam,Wire.atParam_coord,hn]
    rw [he]

def decodeEdge (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    (e : TaggedEdge m n) : OnCarrier :=
  let c := (W e.carrier).evaluate u
  ⟨c,wireParam c ((P e.a).value u),wireParam c ((P e.b).value u)⟩

def GoodSite (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ)
    (l : Fin n) (i : HistPointID m n) : Prop :=
  eval u (P i).den ≠ 0 ∧ ∃ t, ((W l).evaluate u).atParam t = (P i).value u

def Ready (P : SiteMap σ m n) (W : Fin n→PWire σ) (u : σ→ℝ) (e : TaggedEdge m n) :=
  GoodSite P W u e.carrier e.a ∧ GoodSite P W u e.carrier e.b

theorem ready_start {P : SiteMap σ m n} {W : Fin n→PWire σ} {u} {e}
    (h : Ready P W u e) : (decodeEdge P W u e).seg.atParam 0 = (P e.a).value u := by
  rw [OnCarrier.start_eq]; exact wireParam_recovers h.1.2

theorem ready_stop {P : SiteMap σ m n} {W : Fin n→PWire σ} {u} {e}
    (h : Ready P W u e) : (decodeEdge P W u e).seg.atParam 1 = (P e.b).value u := by
  rw [OnCarrier.stop_eq]; exact wireParam_recovers h.2.2

def selectTag {k} (xs : Fin k → TaggedEdge m n) (e : TaggedEdge m n) :
    Option (Fin k) → TaggedEdge m n := Option.elim' e xs

theorem selectTag_decode {k} (xs : Fin k → TaggedEdge m n) (z : TaggedEdge m n)
    (P : SiteMap σ m n) (W : Fin n → PWire σ) (u : σ→ℝ) (i : Option (Fin k)) :
    selected (fun t => decodeEdge P W u (xs t)) (decodeEdge P W u z) i =
      decodeEdge P W u (selectTag xs z i) := by cases i <;> rfl

abbrev TagBook (u : σ→ℝ) (P : SiteMap σ m n) (W : Fin n→PWire σ)
    {k : ℕ} (xs : Fin k → TaggedEdge m n) (z : TaggedEdge m n) :=
    pushBits (fun t => decodeEdge P W u (xs t)) (decodeEdge P W u z)

theorem same_tagged_decision {u v : σ→ℝ} {k}
    (h : ∀ q : StageQuery m n, Agree (eval u (stagePoly old new rows ends q))
      (eval v (stagePoly old new rows ends q)))
    (xs : Fin k → TaggedEdge m n) (z : TaggedEdge m n)
    (gu : ∀ i, Ready (HistAt old new rows ends) new u (selectTag xs z i))
    (gv : ∀ i, Ready (HistAt old new rows ends) new v (selectTag xs z i)) :
    (TagBook u (HistAt old new rows ends) new xs z).choose =
      (TagBook v (HistAt old new rows ends) new xs z).choose := by
  let P := HistAt old new rows ends
  apply stage_determines_push h
  · intro i; simp only [selectTag_decode]; exact ⟨(selectTag xs z i).carrier,rfl,rfl⟩
  · intro i; simp only [selectTag_decode]
    exact ⟨(selectTag xs z i).a,(gu i).1.1,(ready_start (gu i)).symm,(ready_start (gv i)).symm⟩
  · intro i; simp only [selectTag_decode]
    exact ⟨(selectTag xs z i).b,(gu i).2.1,(ready_stop (gu i)).symm,(ready_stop (gv i)).symm⟩

def winnerSite {k} (xs : Fin k→TaggedEdge m n) (z : TaggedEdge m n) : ContactID k → HistPointID m n
  | .oldStart i => (xs i).a
  | .oldEnd i => (xs i).b
  | .newStart => z.a
  | .newEnd => z.b
  | .crossing i => .inr (.inl (.inr ((xs i).carrier,z.carrier)))

/-- Every live contact can be re-encoded by a non-pole token in the original
stage list, including newly introduced interior crossings. -/
theorem valid_site_of_token {u : σ→ℝ} {k} (xs : Fin k→TaggedEdge m n) (z : TaggedEdge m n)
    (ok : ∀ i, Ready (HistAt old new rows ends) new u (selectTag xs z i))
    (q : ContactID k) :
    let P := HistAt old new rows ends
    let A := fun i => decodeEdge P new u (xs i)
    let a := decodeEdge P new u z
    validToken A a q → eval u (P (winnerSite xs z q)).den ≠ 0 ∧
      (P (winnerSite xs z q)).value u = pointAt A a q := by
  intro P A a valid
  cases q with
  | oldStart i => exact ⟨(ok (some i)).1.1,(ready_start (ok (some i))).symm⟩
  | oldEnd i => exact ⟨(ok (some i)).2.1,(ready_stop (ok (some i))).symm⟩
  | newStart => exact ⟨(ok none).1.1,(ready_start (ok none)).symm⟩
  | newEnd => exact ⟨(ok none).2.1,(ready_stop (ok none)).symm⟩
  | crossing i =>
    have hd : eval u (pDen (new (xs i).carrier) (new z.carrier)) ≠ 0 := by
      rw [pDen_eval_cross]; exact valid
    exact ⟨hd,homCross_point _ _ _ hd⟩

#print axioms same_tagged_decision
#print axioms valid_site_of_token
end CWL.Geometry
