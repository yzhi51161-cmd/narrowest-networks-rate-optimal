import CWL.ContactSigns
import CWL.HistoryRelations

/-! A one-push bridge from the actual, polynomial history signature to the
chosen earliest-contact token. The induction data are just the common
indices of the stack's endpoints and carriers. A previously trimmed
endpoint is never rerendered by recursively composing divisions. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n k : ℕ}
variable {old : Fin m → PWire σ} {new : Fin n → PWire σ}
variable {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {u v : σ→ℝ}

abbrev HistAt (old : Fin m→PWire σ) (new : Fin n→PWire σ) (rows : Fin 2→PRow σ)
    (ends : Fin 2→HomPoint σ) := historyPoint old new rows ends

def SharedPoint (point : HistPointID m n → HomPoint σ) (u v : σ→ℝ) (x y : V 2) : Prop :=
  ∃ p, eval u (point p).den ≠ 0 ∧ (point p).value u = x ∧ (point p).value v = y

def SharedLine (new : Fin n → PWire σ) (u v : σ→ℝ) (x y : Wire 2) :=
  ∃ j, (new j).evaluate u = x ∧ (new j).evaluate v = y

theorem pDen_eval_cross (w : σ→ℝ) (a b : PWire σ) :
    eval w (pDen a b) = crossDen (a.evaluate w) (b.evaluate w) := by
  simp [pDen,pCross,crossDen,cross,PWire.evaluate]

theorem homCross_point (w : σ→ℝ) (a b : PWire σ) (hd : eval w (pDen a b) ≠ 0) :
    (homOfCross a b).value w = crossPoint (a.evaluate w) (b.evaluate w) := by
  have hN : eval w (pNum a b) = crossNum (a.evaluate w) (b.evaluate w) := by
    simp [pNum,pCross,subP2,crossNum,cross,PWire.evaluate]
  funext j; simp only [HomPoint.value,homOfCross,crossPoint,Wire.atParam_coord,map_add,map_mul]
  rw [←pDen_eval_cross,←hN]; simp only [PWire.evaluate]
  field_simp [hd] <;> ring

section
variable (h : ∀ q : StageQuery m n, Agree (eval u (stagePoly old new rows ends q))
    (eval v (stagePoly old new rows ends q)))

include h in
theorem matching_parallel {a b c d : Wire 2} (ha : SharedLine new u v a b) (hc : SharedLine new u v c d) :
    crossDen a c = 0 ↔ crossDen b d = 0 := by
  obtain ⟨i,rfl,rfl⟩ := ha; obtain ⟨j,rfl,rfl⟩ := hc
  simpa only [historyWire,Sum.elim_inr,pDen_eval_cross] using
    stage_parallel h (.inr i) (.inr j)

include h in
theorem matching_cross {a b c d : Wire 2} (ha : SharedLine new u v a b) (hc : SharedLine new u v c d) :
    SharedPoint (HistAt old new rows ends) u v (crossPoint a c) (crossPoint b d) := by
  obtain ⟨i,rfl,rfl⟩ := ha; obtain ⟨j,rfl,rfl⟩ := hc
  have pp := stage_parallel h (.inr i) (.inr j)
  change (eval u (pDen (new i) (new j)) = 0 ↔ eval v (pDen (new i) (new j)) = 0) at pp
  by_cases zero : eval u (pDen (new i) (new j)) = 0
  · let q : HistPointID m n := .inr (.inr (.inr i))
    refine ⟨q,?_,?_,?_⟩
    · simp [q,HistAt,historyPoint]
    · have hz := (pDen_eval_cross u (new i) (new j)).symm.trans zero
      simp only [crossPoint,hz,div_zero,Wire.atParam,zero_smul,zero_add]
      funext t; simp [q,HistAt,historyPoint,historyWire,HomPoint.value,PWire.evaluate]
    · have hz := (pDen_eval_cross v (new i) (new j)).symm.trans (pp.mp zero)
      simp only [crossPoint,hz,div_zero,Wire.atParam,zero_smul,zero_add]
      funext t; simp [q,HistAt,historyPoint,historyWire,HomPoint.value,PWire.evaluate]
  · let q : HistPointID m n := .inr (.inl (.inr (i,j)))
    exact ⟨q,zero,homCross_point _ _ _ zero,homCross_point _ _ _ (not_congr pp |>.mp zero)⟩

include h in
theorem sharedPoint_coord {a b c d : V 2}
    (ha : SharedPoint (HistAt old new rows ends) u v a b)
    (hc : SharedPoint (HistAt old new rows ends) u v c d) (j : Fin 2) :
    a j ≤ c j ↔ b j ≤ d j := by
  obtain ⟨p,hp,rfl,rfl⟩ := ha; obtain ⟨q,hq,rfl,rfl⟩ := hc
  simpa only [not_lt] using not_congr (stage_order h q p j hq hp).1

include h in
theorem sharedPoint_inc {x y : V 2} {a b : Wire 2}
    (hp : SharedPoint (HistAt old new rows ends) u v x y) (hl : SharedLine new u v a b) :
    cross (x-a.base) a.dir = 0 ↔ cross (y-b.base) b.dir = 0 := by
  obtain ⟨p,hu,rfl,rfl⟩ := hp
  obtain ⟨i,rfl,rfl⟩ := hl
  let t := historyPoint old new rows ends p
  have hv := (stage_valid h p).mp hu
  have hi := stage_incidence_zero h p (.inr i)
  change (eval u (incTest t (new i))=0 ↔ eval v (incTest t (new i))=0) at hi
  rw [incTest_eval _ _ _ hu,incTest_eval _ _ _ hv] at hi
  simpa only [mul_eq_zero,hu,hv,false_or] using hi

end

/-- Given only the endpoint/line indices shared after the preceding stack
prefix, the entire polynomial stage history fixes the choice for the next
push, including overlaps and singular lines. -/
theorem stage_determines_push
    (h : ∀ q : StageQuery m n, Agree (eval u (stagePoly old new rows ends q))
      (eval v (stagePoly old new rows ends q)))
    (A B : Fin k → OnCarrier) (a b : OnCarrier)
    (line : ∀ i, SharedLine new u v (selected A a i).line (selected B b i).line)
    (hstart : ∀ i, SharedPoint (HistAt old new rows ends) u v
      ((selected A a i).seg.atParam 0) ((selected B b i).seg.atParam 0))
    (hstop : ∀ i, SharedPoint (HistAt old new rows ends) u v
      ((selected A a i).seg.atParam 1) ((selected B b i).seg.atParam 1)) :
    (pushBits A a).choose = (pushBits B b).choose := by
  classical
  have point (q : ContactID k) : SharedPoint (HistAt old new rows ends) u v
      (pointAt A a q) (pointAt B b q) := by
    cases q with
    | oldStart i => exact hstart (some i)
    | oldEnd i => exact hstop (some i)
    | newStart => exact hstart none
    | newEnd => exact hstop none
    | crossing i => exact matching_cross h (line (some i)) (line none)
  apply same_contact_decision
  unfold localSignature
  congr 1
  · funext q; cases q <;> simp only [validToken]
    rename_i i; congr 1; apply propext
    exact not_congr (matching_parallel h (line (some i)) (line none))
  · funext i q
    change decide (cross (pointAt A a q-(selected A a i).line.base) (selected A a i).line.dir = 0) =
      decide (cross (pointAt B b q-(selected B b i).line.base) (selected B b i).line.dir = 0)
    exact decide_eq_decide.mpr (sharedPoint_inc h (point q) (line i))
  · funext p q j; congr 1; apply propext
    exact sharedPoint_coord h (point p) (point q) j

#print axioms stage_determines_push
end CWL.Geometry
