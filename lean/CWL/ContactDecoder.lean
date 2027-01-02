import CWL.FiniteContact
import CWL.Incidence

/-! Finite first-contact decoding for one chronological push. The winning
edge/point token is a function of the finite incidence/order signature.
It makes no query to a network, and arbitrary choices between equal
tokens cannot change the actual geometric point selected. -/
noncomputable section
namespace CWL.Geometry
open CW4 Set

structure OnCarrier where
  line : Wire 2
  start : ℝ
  stop : ℝ

def OnCarrier.seg (c : OnCarrier) : Wire 2 :=
  ⟨c.line.atParam c.start,(c.stop-c.start) • c.line.dir⟩

@[simp] theorem OnCarrier.start_eq (c : OnCarrier) : c.seg.atParam 0 = c.line.atParam c.start := by
  simp [OnCarrier.seg,Wire.atParam]

@[simp] theorem OnCarrier.stop_eq (c : OnCarrier) : c.seg.atParam 1 = c.line.atParam c.stop := by
  funext j; simp [OnCarrier.seg,Wire.atParam_coord,Pi.smul_apply]; ring

def hitTest (e : Wire 2) (p : V 2) : Prop :=
  if e.dir = 0 then p = e.atParam 0 else
  cross (p-e.base) e.dir = 0 ∧ alongLE e (e.atParam 0) p ∧ alongLE e p (e.atParam 1)

theorem hitTest_iff (e : Wire 2) (p : V 2) :
    hitTest e p ↔ ∃ s ∈ Icc (0:ℝ) 1, e.atParam s = p := by
  by_cases he : e.dir = 0
  · rw [hitTest,if_pos he]
    constructor
    · rintro rfl; exact ⟨0,by constructor <;> norm_num,rfl⟩
    · rintro ⟨s,_,rfl⟩; simp [Wire.atParam,he]
  · rw [hitTest,if_neg he]
    constructor
    · rintro ⟨hc,hb⟩
      exact (segment_mem_comparisons he ((line_incidence_iff e p he).2 hc)).2 hb
    · rintro hs
      obtain ⟨t,ht0,ht⟩ := hs
      have hl : ∃ s, e.atParam s = p := ⟨t,ht⟩
      exact ⟨(line_incidence_iff e p he).1 hl,(segment_mem_comparisons he hl).1 ⟨t,ht0,ht⟩⟩

theorem along_of_le (e : Wire 2) {s t : ℝ} (h : s ≤ t) :
    alongLE e (e.atParam s) (e.atParam t) := by
  by_cases he : e.dir = 0
  · simp [alongLE,Wire.atParam,he]
  · exact (alongLE_iff e he s t).2 h

inductive ContactID (n : ℕ)
  | oldStart (i : Fin n)
  | oldEnd (i : Fin n)
  | newStart
  | newEnd
  | crossing (i : Fin n)
  deriving DecidableEq, Fintype

def pointAt {n} (old : Fin n→OnCarrier) (new : OnCarrier) : ContactID n → V 2
  | .oldStart i => (old i).seg.atParam 0
  | .oldEnd i => (old i).seg.atParam 1
  | .newStart => new.seg.atParam 0
  | .newEnd => new.seg.atParam 1
  | .crossing i => crossPoint (old i).line new.line

def validToken {n} (old : Fin n→OnCarrier) (new : OnCarrier) : ContactID n → Prop
  | .crossing i => crossDen (old i).line new.line ≠ 0
  | _ => True

theorem earliest_has_token {n} (old : Fin n→OnCarrier) (new : OnCarrier) {i s t}
    (h : SegmentHit (old i).seg new.seg s t) (hf : Earliest (old i).seg new.seg s) :
    ∃ u, validToken old new u ∧ pointAt old new u = (old i).seg.atParam s := by
  rcases earliest_catalog_candidate (old i).start_eq (old i).stop_eq new.start_eq new.stop_eq h hf
      with he | he | he | ⟨hD,he⟩
  · exact ⟨.oldStart i,trivial,he.symm⟩
  · exact ⟨.newStart,trivial,he.symm⟩
  · exact ⟨.newEnd,trivial,he.symm⟩
  · exact ⟨.crossing i,hD,he.symm⟩

structure PushBits (n : ℕ) where
  hit : Fin n → ContactID n → Bool
  leOn : Fin n → ContactID n → ContactID n → Bool

def pushBits {n} (old : Fin n→OnCarrier) (new : OnCarrier) : PushBits n := by
  classical
  exact ⟨fun i u => decide (validToken old new u ∧ hitTest (old i).seg (pointAt old new u) ∧ hitTest new.seg (pointAt old new u)),
    fun i u v => decide (alongLE (old i).seg (pointAt old new u) (pointAt old new v))⟩

def PushBits.Wins {n} (s : PushBits n) (iu : Fin n × ContactID n) : Prop :=
  s.hit iu.1 iu.2 = true ∧ ∀ j v, s.hit j v = true → iu.1 ≤ j ∧ (iu.1 = j → s.leOn j iu.2 v = true)

def PushBits.choose {n} (s : PushBits n) : Option (Fin n × ContactID n) := by
  classical
  exact if h : ∃ u, s.Wins u then some (Classical.choose h) else none

theorem real_first_wins {n} (old : Fin n→OnCarrier) (new : OnCarrier) {i s t v}
    (hi : SegmentHit (old i).seg new.seg s t) (first : Earliest (old i).seg new.seg s)
    (firstEdge : ∀ j a b, SegmentHit (old j).seg new.seg a b → i ≤ j)
    (valid : validToken old new v) (hv : pointAt old new v = (old i).seg.atParam s) :
    (pushBits old new).Wins (i,v) := by
  classical
  constructor
  · change decide (_ ∧ _) = true
    apply decide_eq_true
    refine ⟨valid,?_⟩
    rw [hv]
    exact ⟨(hitTest_iff ..).2 ⟨s,hi.1,rfl⟩,(hitTest_iff ..).2 ⟨t,hi.2.1,hi.2.2.symm⟩⟩
  · intro j u hu
    change decide (_ ∧ _) = true at hu
    have htrue := (of_decide_eq_true hu).2
    obtain ⟨a,ha,he₁⟩ := (hitTest_iff ..).1 htrue.1
    obtain ⟨b,hb,he₂⟩ := (hitTest_iff ..).1 htrue.2
    have hseg : SegmentHit (old j).seg new.seg a b := ⟨ha,hb,he₁.trans he₂.symm⟩
    refine ⟨firstEdge j a b hseg,?_⟩
    intro hji; change i=j at hji; subst j
    change decide _ = true; apply decide_eq_true
    rw [hv,←he₁]
    exact along_of_le _ (first a b hseg)

theorem push_winners_exist {n} (old : Fin n→OnCarrier) (new : OnCarrier)
    (h : ∃ i s t, SegmentHit (old i).seg new.seg s t) :
    ∃ u, (pushBits old new).Wins u := by
  obtain ⟨i,s,t,hi,first,firstEdge⟩ := earliest_on_stack (fun j => (old j).seg) new.seg h
  obtain ⟨v,valid,hv⟩ := earliest_has_token old new hi first
  exact ⟨(i,v),real_first_wins old new hi first firstEdge valid hv⟩

theorem push_winners_unique {n} (old : Fin n→OnCarrier) (new : OnCarrier)
    {iu jv : Fin n × ContactID n} (hu : (pushBits old new).Wins iu)
    (hv : (pushBits old new).Wins jv) :
    iu.1 = jv.1 ∧ pointAt old new iu.2 = pointAt old new jv.2 := by
  classical
  obtain ⟨i,u⟩ := iu; obtain ⟨j,v⟩ := jv
  have hij : i=j := le_antisymm (hu.2 j v hv.1).1 (hv.2 i u hu.1).1
  subst j; refine ⟨rfl,?_⟩
  have hpu := (hu.2 i v hv.1).2 rfl
  have hpv := (hv.2 i u hu.1).2 rfl
  change decide _ = true at hpu hpv
  have hu' := hu.1; have hv' := hv.1
  change decide (_ ∧ _) = true at hu' hv'
  obtain ⟨s,_,hs⟩ := (hitTest_iff ..).1 (of_decide_eq_true hu').2.1
  obtain ⟨t,_,ht⟩ := (hitTest_iff ..).1 (of_decide_eq_true hv').2.1
  rw [←hs,←ht]
  by_cases hn : (old i).seg.dir=0
  · simp [Wire.atParam,hn]
  · have hab := of_decide_eq_true hpu; have hba := of_decide_eq_true hpv
    rw [←hs,←ht] at hab hba
    exact congrArg _ (le_antisymm ((alongLE_iff _ hn _ _).1 hab) ((alongLE_iff _ hn _ _).1 hba))

/-- The actual point selected by the finite sign-table decoder is a real
first contact on the original retained stack. Its candidate ID may differ
from another equal-coordinate ID; its geometry never does. -/
theorem chosen_is_real_first {n} (old : Fin n→OnCarrier) (new : OnCarrier)
    (h : ∃ i s t, SegmentHit (old i).seg new.seg s t) :
    ∃ (z : Fin n × ContactID n) (s t : ℝ), (pushBits old new).choose = some z ∧
      SegmentHit (old z.1).seg new.seg s t ∧ Earliest (old z.1).seg new.seg s ∧
      pointAt old new z.2 = (old z.1).seg.atParam s ∧
      ∀ j a b, SegmentHit (old j).seg new.seg a b → z.1 ≤ j := by
  classical
  obtain ⟨i,s,t,hi,first,firstEdge⟩ := earliest_on_stack (fun j => (old j).seg) new.seg h
  obtain ⟨u,valid,hu⟩ := earliest_has_token old new hi first
  have hw := real_first_wins old new hi first firstEdge valid hu
  have hex : ∃ z, (pushBits old new).Wins z := ⟨(i,u),hw⟩
  let z := Classical.choose hex
  have hz : (pushBits old new).Wins z := Classical.choose_spec hex
  obtain ⟨eqidx,eqpos⟩ := push_winners_unique old new hz hw
  change z.1=i at eqidx
  refine ⟨z,s,t,by simp [PushBits.choose,hex,z],?_,?_,?_,?_⟩
  · simpa [eqidx] using hi
  · simpa [eqidx] using first
  · rw [eqidx]; exact eqpos.trans hu
  · simpa [eqidx] using firstEdge

#print axioms chosen_is_real_first
#print axioms push_winners_exist
#print axioms push_winners_unique
end CWL.Geometry
