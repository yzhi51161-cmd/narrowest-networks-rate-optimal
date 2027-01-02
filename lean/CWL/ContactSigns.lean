import CWL.ContactDecoder

/-! Coordinate orders on the finite point tokens, carrier incidences, and
explicit pole-validity booleans suffice to compute the first contact.
This lemma does not require any reciprocal or order comparison of an
unrecorded, recursively represented trimming coordinate. -/
noncomputable section
namespace CWL.Geometry
open CW4

theorem same_coord_iff (a b : ℝ) : a = b ↔ a ≤ b ∧ b ≤ a := le_antisymm_iff

def endpointAxis (a b : V 2) : Fin 2 := if a 0 = b 0 then 1 else 0
def endpointLE (a b p q : V 2) :=
  let j := endpointAxis a b
  if a j < b j then p j ≤ q j else q j ≤ p j

theorem alongLE_endpoints (e : Wire 2) (p q : V 2) :
    alongLE e p q ↔ endpointLE (e.atParam 0) (e.atParam 1) p q := by
  have ha : endpointAxis (e.atParam 0) (e.atParam 1) = orderAxis e := by
    by_cases h : e.dir 0 = 0 <;> simp [endpointAxis,orderAxis,Wire.atParam_coord,h]
  simp only [alongLE,endpointLE,ha,Wire.atParam_coord,zero_mul,zero_add,one_mul,lt_add_iff_pos_left]

theorem dir_zero_endpoints (e : Wire 2) : e.dir=0 ↔ e.atParam 0=e.atParam 1 := by
  constructor
  · intro h; simp [Wire.atParam,h]
  · intro h; funext j; have hj := congrFun h j
    simp only [Wire.atParam_coord,zero_mul,zero_add,one_mul] at hj
    change e.dir j = 0; linarith

theorem cross_with_segment (c : OnCarrier) (p : V 2) :
    cross (p-c.seg.base) c.seg.dir = (c.stop-c.start)*cross (p-c.line.base) c.line.dir := by
  simp only [OnCarrier.seg,cross,Pi.sub_apply,Wire.atParam_coord,Pi.smul_apply,smul_eq_mul]; ring

theorem hitTest_carrier (c : OnCarrier) (p : V 2) : hitTest c.seg p ↔
    (if c.seg.atParam 0 = c.seg.atParam 1 then p=c.seg.atParam 0 else
      cross (p-c.line.base) c.line.dir = 0 ∧
      endpointLE (c.seg.atParam 0) (c.seg.atParam 1) (c.seg.atParam 0) p ∧
      endpointLE (c.seg.atParam 0) (c.seg.atParam 1) p (c.seg.atParam 1)) := by
  by_cases h : c.seg.dir=0
  · simp [hitTest,h,(dir_zero_endpoints c.seg).1 h]
  · have h' : c.stop-c.start ≠ 0 := by
      intro hz; apply h; simp [OnCarrier.seg,hz]
    have neEnd : c.seg.atParam 0 ≠ c.seg.atParam 1 := fun e => h ((dir_zero_endpoints _).2 e)
    rw [if_neg neEnd]
    simp only [hitTest,if_neg h,cross_with_segment,mul_eq_zero,h',false_or,alongLE_endpoints]

structure LocalSignature (n : ℕ) where
  valid : ContactID n → Bool
  onCarrier : Option (Fin n) → ContactID n → Bool
  leCoord : ContactID n → ContactID n → Fin 2 → Bool

def startID {n} : Option (Fin n) → ContactID n
  | none => .newStart
  | some i => .oldStart i

def stopID {n} : Option (Fin n) → ContactID n
  | none => .newEnd
  | some i => .oldEnd i

def selected {n} (old : Fin n→OnCarrier) (new : OnCarrier) : Option (Fin n) → OnCarrier
  | none => new
  | some i => old i

theorem pointAt_start {n} (old : Fin n→OnCarrier) (new : OnCarrier) (i) :
    pointAt old new (startID i) = (selected old new i).seg.atParam 0 := by cases i <;> rfl

theorem pointAt_stop {n} (old : Fin n→OnCarrier) (new : OnCarrier) (i) :
    pointAt old new (stopID i) = (selected old new i).seg.atParam 1 := by cases i <;> rfl

def localSignature {n} (old : Fin n→OnCarrier) (new : OnCarrier) : LocalSignature n := by
  classical
  exact ⟨fun v => decide (validToken old new v), fun i v =>
    let e := (selected old new i).line
    decide (cross (pointAt old new v-e.base) e.dir = 0),
    fun u v j => decide (pointAt old new u j ≤ pointAt old new v j)⟩

def LocalSignature.eqAt {n} (S : LocalSignature n) (p q : ContactID n) (j : Fin 2) :=
  S.leCoord p q j = true ∧ S.leCoord q p j = true

def LocalSignature.samePt {n} (S : LocalSignature n) (p q : ContactID n) := ∀ j, S.eqAt p q j

def LocalSignature.before {n} (S : LocalSignature n) (a b p q : ContactID n) : Prop := by
  classical
  let j : Fin 2 := if S.eqAt a b 0 then 1 else 0
  exact if S.leCoord b a j = false then S.leCoord p q j = true else S.leCoord q p j = true

def LocalSignature.onSegment {n} (S : LocalSignature n) (i : Option (Fin n)) (p : ContactID n) : Prop := by
  classical
  let a := startID i; let b := stopID i
  exact if S.samePt a b then S.samePt p a else S.onCarrier i p = true ∧
    S.before a b a p ∧ S.before a b p b

def LocalSignature.bits {n} (S : LocalSignature n) : PushBits n := by
  classical
  exact ⟨fun i p => decide (S.valid p=true ∧ S.onSegment (some i) p ∧ S.onSegment none p),
         fun i p q => decide (S.before (startID (.some i)) (stopID (.some i)) p q)⟩

theorem local_eqAt {n} (old : Fin n→OnCarrier) (new : OnCarrier) (p q j) :
    (localSignature old new).eqAt p q j ↔ pointAt old new p j = pointAt old new q j := by
  simp only [LocalSignature.eqAt,localSignature,decide_eq_true_eq]
  exact le_antisymm_iff.symm

theorem local_samePt {n} (old : Fin n→OnCarrier) (new : OnCarrier) (p q) :
    (localSignature old new).samePt p q ↔ pointAt old new p = pointAt old new q := by
  simp [LocalSignature.samePt,local_eqAt,funext_iff]

theorem local_before {n} (old : Fin n→OnCarrier) (new : OnCarrier) (a b p q) :
    (localSignature old new).before a b p q ↔
      endpointLE (pointAt old new a) (pointAt old new b) (pointAt old new p) (pointAt old new q) := by
  unfold LocalSignature.before
  simp only [local_eqAt]
  simp only [endpointLE,endpointAxis,localSignature,decide_eq_false_iff_not,not_le,decide_eq_true_eq]

theorem local_inside {n} (old : Fin n→OnCarrier) (new : OnCarrier) (i p) :
    (localSignature old new).onSegment i p ↔ hitTest (selected old new i).seg (pointAt old new p) := by
  rw [hitTest_carrier]
  simp only [LocalSignature.onSegment,local_samePt,local_before,pointAt_start,pointAt_stop]
  simp [localSignature]

theorem bits_from_signature {n} (old : Fin n→OnCarrier) (new : OnCarrier) :
    (localSignature old new).bits = pushBits old new := by
  classical
  unfold LocalSignature.bits pushBits
  congr 1
  · funext i p
    simp only [local_inside,selected]
    simp only [localSignature,decide_eq_true_eq]
  · funext i p q
    simp only [local_before,pointAt_start,pointAt_stop,selected]
    rw [alongLE_endpoints]

theorem same_contact_decision {n} (old old' : Fin n→OnCarrier) (new new' : OnCarrier)
    (h : localSignature old new = localSignature old' new') :
    (pushBits old new).choose = (pushBits old' new').choose := by
  rw [←bits_from_signature,←bits_from_signature,h]

#print axioms same_contact_decision
end CWL.Geometry
