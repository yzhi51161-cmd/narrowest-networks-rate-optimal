import CWL.TaggedReplay

/-! Replacing raw visit ordinals by actual (old maximal-edge, gate-trits)
identifiers does not change a single geometric decision. No monotonicity
or injectivity of the replacement is necessary for this commutation. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n : ℕ}
variable (old : Fin m→PWire σ) (new : Fin n→PWire σ) (rows : Fin 2→PRow σ)
variable (ends : Fin 2→HomPoint σ) (u : σ→ℝ)

def reId (f : ℕ→ℕ) (e : TaggedEdge m n) : TaggedEdge m n := {e with origin:=f e.origin}

def indexedPush {k : ℕ} (xs : Fin k→TaggedEdge m n) (st : List (TaggedEdge m n)) (z : TaggedEdge m n) :
    List (TaggedEdge m n) :=
  let P := HistAt old new rows ends
  match (TagBook u P new xs z).choose with
  | none => st ++ keepPositive P u z
  | some (i,c) =>
    let q := winnerSite xs z c
    st.take i.val ++ keepPositive P u {(xs i) with b:=q} ++ keepPositive P u {z with a:=q}

theorem snap_indexed (st : List (TaggedEdge m n)) (z : TaggedEdge m n) {k} (hk : st.length=k)
    (xs : Fin k→TaggedEdge m n) (hx : ∀i, st.get (Fin.cast hk.symm i)=xs i) :
    snapPush old new rows ends u st z=indexedPush old new rows ends u xs st z := by
  subst k
  have h : st.get=xs := funext hx
  subst xs
  cases e : (TagBook u (HistAt old new rows ends) new st.get z).choose with
  | none => simp [snapPush,indexedPush,e]
  | some r => rcases r with ⟨i,q⟩; simp [snapPush,indexedPush,e]

theorem keeps_renamed (P : SiteMap σ m n) (w : σ→ℝ) (f : ℕ→ℕ) (e : TaggedEdge m n) :
    keepPositive P w (reId f e)=(keepPositive P w e).map (reId f) := by
  classical
  unfold keepPositive reId; split <;> simp_all

theorem winning_name_unchanged {k} (f : ℕ→ℕ) (xs : Fin k→TaggedEdge m n)
    (z : TaggedEdge m n) (q : ContactID k) :
    winnerSite (reId f ∘ xs) (reId f z) q=winnerSite xs z q := by
  cases q <;> rfl

theorem indexed_rename {k} (f : ℕ→ℕ) (xs : Fin k→TaggedEdge m n)
    (st : List (TaggedEdge m n)) (z : TaggedEdge m n) :
    indexedPush old new rows ends u (reId f ∘ xs) (st.map (reId f)) (reId f z) =
      (indexedPush old new rows ends u xs st z).map (reId f) := by
  let P := HistAt old new rows ends
  have heq : (TagBook u P new (reId f ∘ xs) (reId f z)).choose =
      (TagBook u P new xs z).choose := rfl
  cases hh : (TagBook u P new xs z).choose with
  | none =>
    have h' := heq.trans hh
    dsimp only [indexedPush]
    rw [show (TagBook u (HistAt old new rows ends) new (reId f ∘ xs) (reId f z)).choose=none from h',
        show (TagBook u (HistAt old new rows ends) new xs z).choose=none from hh]
    simp only [List.map_append,keeps_renamed]
  | some r =>
    obtain ⟨i,c⟩ := r
    have h' := heq.trans hh
    dsimp only [indexedPush]
    rw [show (TagBook u (HistAt old new rows ends) new (reId f ∘ xs) (reId f z)).choose=some (i,c) from h',
        show (TagBook u (HistAt old new rows ends) new xs z).choose=some (i,c) from hh]
    simp only [winning_name_unchanged,List.map_append,List.map_take,Function.comp_apply]
    let g := winnerSite xs z c
    change _ ++ keepPositive P u (reId f {(xs i) with b:=g}) ++ keepPositive P u (reId f {z with a:=g})=_
    rw [keeps_renamed,keeps_renamed]

theorem snap_rename (f : ℕ→ℕ) (st : List (TaggedEdge m n)) (z : TaggedEdge m n) :
    snapPush old new rows ends u (st.map (reId f)) (reId f z) =
      (snapPush old new rows ends u st z).map (reId f) := by
  rw [snap_indexed old new rows ends u (st.map (reId f)) (reId f z) (List.length_map (f:=reId f))
    (reId f ∘ st.get) (by intro i; simp [List.get_eq_getElem])]
  rw [snap_indexed old new rows ends u st z rfl st.get (fun _ => rfl)]
  exact indexed_rename old new rows ends u f st.get st z

theorem replay_rename (f : ℕ→ℕ) (st input : List (TaggedEdge m n)) :
    (input.map (reId f)).foldl (snapPush old new rows ends u) (st.map (reId f)) =
      (input.foldl (snapPush old new rows ends u) st).map (reId f) := by
  induction input generalizing st with
  | nil => rfl
  | cons z input ih =>
    simp only [List.map_cons,List.foldl_cons,snap_rename,ih]

#print axioms replay_rename
end CWL.Geometry
