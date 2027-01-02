import CWL.LayerExecution
import CWL.ReplayBudget
import CWL.ActualTrace

/-! Connect the exact program stage to its original-input trace budget.
All primitive and retained-record endpoints are expressly marked as
exceptions, in addition to the fixed line-arrangement event catalogue. -/
noncomputable section
namespace CWL
open CW4 Set Geometry
variable {σ : Type*} {m n : ℕ}
variable {old : Fin m→PWire σ} {new : Fin n→PWire σ}
variable {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}

def visitEndpoints {z : ℝ→V 2} {H : Set ℝ} (xs : List (PrescribedInput z H)) : Finset (V 2) := by
  classical
  exact (xs.flatMap fun x => [z x.first,z x.last]).toFinset

def recordEndpoints (z : ℝ→V 2) (rs : List Piece) : Finset (V 2) := by
  classical
  exact (rs.flatMap fun r => [z r.lo,z r.hi]).toFinset

theorem visitEndpoints_card {z : ℝ→V 2} {H : Set ℝ} (xs : List (PrescribedInput z H)) :
    (visitEndpoints xs).card ≤ 2*xs.length := by
  classical
  unfold visitEndpoints
  apply (List.toFinset_card_le _).trans
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
    omega

theorem recordEndpoints_card (z : ℝ→V 2) (rs : List Piece) :
    (recordEndpoints z rs).card ≤ 2*rs.length := by
  classical
  unfold recordEndpoints
  apply (List.toFinset_card_le _).trans
  induction rs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
    omega

theorem chronological_count {N : ℕ} {rs : List Piece} (h : Chronological N rs) : rs.length≤N := by
  classical
  let S := (rs.map Piece.source).toFinset
  have hc : S.card=rs.length := by
    dsimp only [S]
    rw [List.toFinset_card_of_nodup h.id_invariant.1,List.length_map]
  have hS : S ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (h.id_invariant.2 i (List.mem_toFinset.mp hi))
  exact hc ▸ ((Finset.card_le_card hS).trans_eq (Finset.card_range N))

/-- The augmented endpoint catalogue still fits the absolute quadratic
budget. Visit count uses the already coalesced previous edge bound. -/
theorem augmented_stage_budget (j e k r p events : ℕ)
    (he : e ≤ (2*j+1)^2+1) (hk : k ≤ 4*e) (hr : r ≤ k+1)
    (hp : p ≤ (2*j+3)^2+(2*j+3)+2+2*(2*j+1)+(2*j+1)^2)
    (hev : events ≤ p+2*k+2*r) : k+events≤100*(j+1)^2 := by
  have H : k+events ≤ 20*((2*j+1)^2+1) +
      (2*j+3)^2+(2*j+3)+2+2*(2*j+1)+(2*j+1)^2+2 := by omega
  apply H.trans
  have hpoly : 20*((2*j+1)^2+1) +
      (2*j+3)^2+(2*j+3)+2+2*(2*j+1)+(2*j+1)^2+2 =
      88*j^2+102*j+59 := by ring
  rw [hpoly]
  nlinarith

/-- One exact physical program stage supplies all the data for extending
the chosen global trace. No unlinked existential choice of a different
geometric arc is used in the count. The raw source chronology is retained
together with its semantic-origin relabeled tagged numerical stack. -/
theorem prescribed_trace_stage {L : ℕ} (w : Coord 2 L→ℝ) (j e : ℕ)
    (F : TraceFamily (weights w) j 100)
    (xs : List (PrescribedInput (layerState (weights w) (j+1))
      (spanUnion (erasedInputs F.lost j))))
    (X : ExactInputs (layerState (weights w) (j+1))
      (spanUnion (erasedInputs F.lost j)) 0 1 (F.retained j) xs)
    (he : e ≤ (2*j+1)^2+1) (hsize : xs.length ≤ 4*e)
    (u : σ→ℝ) (input : List (TaggedEdge m n))
    (hxl : List.Forall₂ (fun P tag => Ready (HistAt old new rows ends) new u tag ∧
      numericalEdge (HistAt old new rows ends) new u tag=GeometricSegment P.piece) xs input) :
    ∃ (T : TraceFamily (weights w) (j+1) 100) (rs : List Piece),
      TaggedTrace (layerState (weights w) (j+1)) (prescribedOrigins 0 xs) 0 1 (T.retained (j+1)) rs ∧
      Chronological (1+input.length) rs ∧ NoReturn (layerState (weights w) (j+1)) (T.retained (j+1)) ∧
      labeledNumericalStack (HistAt old new rows ends) new u
        (input.foldl (snapPush old new rows ends u) []) =
        (movingGeometry (rawGeometry (layerState (weights w) (j+1)) rs)).map (fun p =>
          (visitOrigin 1 input p.1,p.2)) ∧
      (∀ k ≤ j, T.retained k=F.retained k) ∧
      (∀ x, traceGood T x → traceGood F x ∧
        layerState (weights w) (j+1) x ∉ geometricExceptions w j ∧
        layerState (weights w) (j+1) x ∉ visitEndpoints xs ∧
        layerState (weights w) (j+1) x ∉ recordEndpoints (layerState (weights w) (j+1)) rs) := by
  classical
  let z := layerState (weights w) (j+1)
  obtain ⟨S,rs,hOr,hSpans,hTrace,hChron,hNo,hNum⟩ :=
    ExactInputs.runProgram u X (continuous_layerState (weights w) (j+1)) input hxl
  let Q := geometricExceptions w j ∪ visitEndpoints xs ∪ recordEndpoints z rs
  have hcard : Q.card ≤ (geometricExceptions w j).card + 2*input.length + 2*rs.length := by
    calc Q.card ≤ (geometricExceptions w j ∪ visitEndpoints xs).card + (recordEndpoints z rs).card :=
           Finset.card_union_le _ _
         _ ≤ ((geometricExceptions w j).card+(visitEndpoints xs).card)+(recordEndpoints z rs).card :=
           Nat.add_le_add_right (Finset.card_union_le _ _) _
         _ ≤ _ := by
           rw [←hxl.length_eq]
           exact Nat.add_le_add (Nat.add_le_add_left (visitEndpoints_card xs) _) (recordEndpoints_card z rs)
  have hr := chronological_count hChron
  have hInput : input.length≤4*e := hxl.length_eq ▸ hsize
  have hCount := augmented_stage_budget j e input.length rs.length (geometricExceptions w j).card
    Q.card he hInput (by omega) (geometricExceptions_card w j) hcard
  have hsCount : S.spans.length+Q.card≤100*(j+1)^2 := by rw [hSpans]; exact hCount
  obtain ⟨T,hT,hOld,hActual,hGood⟩ := extend_with_stack_linked F S hOr Q hsCount
  refine ⟨T,rs,?_,hChron,?_,hNum,hOld,?_⟩
  · rw [hT]; exact hTrace
  · rw [hT]; exact hNo
  · intro x hx
    obtain ⟨hprev,hspan,hevent⟩ := hGood x hx
    exact ⟨hprev,fun h=>hevent (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))),
      fun h=>hevent (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))),
      fun h=>hevent (Finset.mem_union.mpr (Or.inr h))⟩

#print axioms prescribed_trace_stage
end CWL
