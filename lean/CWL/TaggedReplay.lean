import CWL.TaggedStack

/-! Recoding the retained stack after a real intersection and iterating a
finite same-stage push list. Truncations are labeled by original catalogue
sites. Point pieces are suppressed by endpoint equality. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n : ℕ}
variable {old : Fin m→PWire σ} {new : Fin n→PWire σ}
variable {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}

theorem PushBits.choose_wins {k} {s : PushBits k} {q} (h : s.choose = some q) : s.Wins q := by
  classical
  unfold PushBits.choose at h; split at h
  · rename_i hex; have hq := Option.some.inj h; rw [← hq]; exact Classical.choose_spec hex
  · contradiction

theorem OnCarrier.param_rel (c : OnCarrier) (s : ℝ) :
    c.seg.atParam s = c.line.atParam ((1-s)*c.start+s*c.stop) :=
  interpolate_on_carrier c.start_eq c.stop_eq s

theorem chosen_site_ready {u} {k} (xs : Fin k→TaggedEdge m n) (z : TaggedEdge m n)
    (ok : ∀ i, Ready (HistAt old new rows ends) new u (selectTag xs z i))
    (r : Fin k × ContactID k)
    (hr : (TagBook u (HistAt old new rows ends) new xs z).choose = some r) :
    let P := HistAt old new rows ends
    let q := winnerSite xs z r.2
    GoodSite P new u (xs r.1).carrier q ∧ GoodSite P new u z.carrier q := by
  classical
  let P := HistAt old new rows ends
  let A := fun i => decodeEdge P new u (xs i)
  let a := decodeEdge P new u z
  let q := winnerSite xs z r.2
  have hw := (PushBits.choose_wins hr).1
  change decide (validToken A a r.2 ∧ hitTest (A r.1).seg (pointAt A a r.2) ∧
    hitTest a.seg (pointAt A a r.2)) = true at hw
  obtain ⟨hv,h₁,h₂⟩ := of_decide_eq_true hw
  obtain ⟨nonpole,he⟩ := valid_site_of_token xs z ok r.2 hv
  obtain ⟨s,_,hs⟩ := (hitTest_iff ..).1 h₁
  obtain ⟨t,_,ht⟩ := (hitTest_iff ..).1 h₂
  change GoodSite P new u (xs r.1).carrier q ∧ GoodSite P new u z.carrier q
  refine ⟨⟨nonpole,⟨(1-s)*(A r.1).start+s*(A r.1).stop,?_⟩⟩,
    ⟨nonpole,⟨(1-t)*a.start+t*a.stop,?_⟩⟩⟩
  · exact ((A r.1).param_rel s).symm.trans (hs.trans he.symm)
  · exact (a.param_rel t).symm.trans (ht.trans he.symm)

def keepPositive (P : SiteMap σ m n) (u : σ→ℝ) (e : TaggedEdge m n) : List (TaggedEdge m n) := by
  classical
  exact if (P e.a).value u = (P e.b).value u then [] else [e]

theorem keep_mem {P : SiteMap σ m n} {u : σ→ℝ} {e s : TaggedEdge m n}
    (h : s ∈ keepPositive P u e) : s=e := by
  classical
  unfold keepPositive at h
  split at h
  · contradiction
  · simpa using h

def snapPush (old : Fin m→PWire σ) (new : Fin n→PWire σ) (rows : Fin 2→PRow σ)
    (ends : Fin 2→HomPoint σ) (u : σ→ℝ) (xs : List (TaggedEdge m n)) (z : TaggedEdge m n) :
    List (TaggedEdge m n) :=
  let P := HistAt old new rows ends
  match (TagBook u P new xs.get z).choose with
  | none => xs ++ keepPositive P u z
  | some (i,c) =>
    let q := winnerSite xs.get z c
    let oldEdge := xs.get i
    xs.take i.val ++ keepPositive P u {oldEdge with b:=q} ++ keepPositive P u {z with a:=q}

theorem snapPush_ready {u} (xs : List (TaggedEdge m n)) (z : TaggedEdge m n)
    (ok : ∀ e ∈ xs, Ready (HistAt old new rows ends) new u e)
    (hz : Ready (HistAt old new rows ends) new u z) :
    ∀ e ∈ snapPush old new rows ends u xs z, Ready (HistAt old new rows ends) new u e := by
  classical
  let P := HistAt old new rows ends
  have hs : ∀ i, Ready P new u (selectTag xs.get z i) := by
    intro i; cases i with
    | none => exact hz
    | some i => exact ok _ (List.get_mem ..)
  intro e he
  dsimp only [snapPush] at he
  split at he
  · rcases List.mem_append.mp he with he|he
    · exact ok e he
    · rw [keep_mem he]; exact hz
  · rename_i i c h
    have hh := chosen_site_ready xs.get z hs (i,c) h
    rcases List.mem_append.mp he with pre | inn
    · rcases List.mem_append.mp pre with pre | cut
      · exact ok e (List.mem_of_mem_take pre)
      · rw [keep_mem cut]; exact ⟨(ok _ (List.get_mem ..)).1,hh.1⟩
    · rw [keep_mem inn]; exact ⟨hh.2,hz.2⟩


theorem same_keepPositive {u v : σ→ℝ} (e : TaggedEdge m n)
    (h : ∀ q : StageQuery m n, Agree (eval u (stagePoly old new rows ends q))
      (eval v (stagePoly old new rows ends q)))
    (ha : eval u ((HistAt old new rows ends) e.a).den ≠ 0)
    (hb : eval u ((HistAt old new rows ends) e.b).den ≠ 0) :
    keepPositive (HistAt old new rows ends) u e = keepPositive (HistAt old new rows ends) v e := by
  classical
  let P := HistAt old new rows ends
  have he : (P e.a).value u = (P e.b).value u ↔ (P e.a).value v = (P e.b).value v := by
    simp only [funext_iff]; exact forall_congr' (fun j => (stage_order h e.a e.b j ha hb).2)
  change (if (P e.a).value u = (P e.b).value u then [] else [e]) =
    (if (P e.a).value v = (P e.b).value v then [] else [e])
  by_cases eq : (P e.a).value u = (P e.b).value u
  · simp [eq,he.mp eq]
  · have hv : (P e.a).value v ≠ (P e.b).value v := fun g => eq (he.mpr g)
    rw [if_neg eq,if_neg hv]

theorem snapPush_same {u v : σ→ℝ} (xs : List (TaggedEdge m n)) (z : TaggedEdge m n)
    (h : ∀ q : StageQuery m n, Agree (eval u (stagePoly old new rows ends q))
      (eval v (stagePoly old new rows ends q)))
    (gu : ∀ i, Ready (HistAt old new rows ends) new u (selectTag xs.get z i))
    (gv : ∀ i, Ready (HistAt old new rows ends) new v (selectTag xs.get z i)) :
    snapPush old new rows ends u xs z = snapPush old new rows ends v xs z := by
  let P := HistAt old new rows ends
  have hc := same_tagged_decision h xs.get z gu gv
  cases hh : (TagBook v P new xs.get z).choose with
  | none =>
    change (TagBook v (HistAt old new rows ends) new xs.get z).choose = none at hh
    have hu := hc.trans hh
    simp only [snapPush,hu,hh]
    exact congrArg (xs++·) (same_keepPositive z h (gu none).1.1 (gu none).2.1)
  | some r =>
    obtain ⟨i,c⟩ := r
    change (TagBook v (HistAt old new rows ends) new xs.get z).choose = some (i,c) at hh
    have hu := hc.trans hh
    have hq := chosen_site_ready xs.get z gu (i,c) hu
    simp only [snapPush,hu,hh]
    let q := winnerSite xs.get z c
    have ha := same_keepPositive {(xs.get i) with b:=q} h (gu (some i)).1.1 hq.1.1
    have hb := same_keepPositive {z with a:=q} h hq.2.1 (gu none).2.1
    rw [ha,hb]

/-- A whole finite push history, not just its first comparison. Endpoint
and carrier indices are reused, and all crops preserve readiness, so the
per-push argument does not multiply the independent sign-pattern cost. -/
theorem same_stage_replay {u v : σ→ℝ} (input : List (TaggedEdge m n))
    (h : ∀ q : StageQuery m n, Agree (eval u (stagePoly old new rows ends q))
      (eval v (stagePoly old new rows ends q)))
    (hu : ∀ e ∈ input, Ready (HistAt old new rows ends) new u e)
    (hv : ∀ e ∈ input, Ready (HistAt old new rows ends) new v e)
    (initial : List (TaggedEdge m n))
    (iu : ∀ e ∈ initial, Ready (HistAt old new rows ends) new u e)
    (iv : ∀ e ∈ initial, Ready (HistAt old new rows ends) new v e) :
    input.foldl (snapPush old new rows ends u) initial =
      input.foldl (snapPush old new rows ends v) initial := by
  induction input generalizing initial with
  | nil => rfl
  | cons z ys ih =>
    have zu := hu z (by simp); have zv := hv z (by simp)
    have h₀ : ∀ i, Ready (HistAt old new rows ends) new u (selectTag initial.get z i) := by
      intro i; cases i with
      | none => exact zu
      | some j => exact iu _ (List.get_mem ..)
    have h₁ : ∀ i, Ready (HistAt old new rows ends) new v (selectTag initial.get z i) := by
      intro i; cases i with
      | none => exact zv
      | some j => exact iv _ (List.get_mem ..)
    have eq := snapPush_same initial z h h₀ h₁
    simp only [List.foldl_cons]
    rw [eq]
    apply ih (fun e he => hu e (by simp [he])) (fun e he => hv e (by simp [he]))
    · rw [←eq]; exact snapPush_ready initial z iu zu
    · exact snapPush_ready initial z iv zv

#print axioms snapPush_ready
#print axioms same_stage_replay
end CWL.Geometry
