import CWL.CapacityBase
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Logic.Equiv.Fin.Basic

/-! Finite descriptions of conditional sample histories. No assumption on the
cardinality of the underlying family of real parameter choices is needed. -/
noncomputable section
open MvPolynomial

namespace CWL

def Codes {A B : Type} (f : A → B) (m : ℕ) : Prop :=
  ∃ tag : A → Fin m, ∀ a b, tag a = tag b → f a = f b

def observed {A B : Type} [Fintype B] (f : A → B) : Finset B := by
  classical exact Finset.univ.filter (fun b => ∃ a, f a = b)

theorem mem_observed {A B : Type} [Fintype B] (f : A → B) (b : B) :
    b ∈ observed f ↔ ∃ a, f a = b := by classical simp [observed]

theorem codes_iff_card {A B : Type} [Fintype B] (f : A → B) (m : ℕ) :
    Codes f m ↔ (observed f).card ≤ m := by
  classical
  constructor
  · rintro ⟨tag,htag⟩
    have rep (y : ↥(observed f)) : ∃ a, f a = y := (mem_observed f y).1 y.property
    choose a ha using rep
    have hi : Function.Injective (fun y => tag (a y)) := by
      intro x y h
      exact Subtype.ext ((ha x).symm.trans ((htag (a x) (a y) h).trans (ha y)))
    simpa using Fintype.card_le_of_injective _ hi
  · intro h
    let val (x : A) : ↥(observed f) := ⟨f x,(mem_observed f _).2 ⟨x,rfl⟩⟩
    have h' : Fintype.card ↥(observed f) ≤ m := by simpa using h
    let e := Fintype.equivFin ↥(observed f)
    refine ⟨fun x => Fin.castLE h' (e (val x)), fun a b he => ?_⟩
    have H : e (val a) = e (val b) := Fin.ext (congrArg (fun t : Fin m => t.val) he)
    exact congrArg Subtype.val (e.injective H)

theorem Codes.mono {A B : Type} {f : A → B} {m n} (h : Codes f m) (hm : m ≤ n) :
    Codes f n := by
  obtain ⟨tag,ht⟩ := h
  exact ⟨fun a => Fin.castLE hm (tag a),fun a b he => ht a b (Fin.ext (congrArg (fun t : Fin n => t.val) he))⟩

theorem Codes.pull {A B V : Type} {f : A → B} {m} (h : Codes f m) (v : V → A) :
    Codes (fun x => f (v x)) m :=
  let ⟨tag,ht⟩ := h
  ⟨fun x => tag (v x),fun a b he => ht (v a) (v b) he⟩

theorem Codes.read {A B V : Type} {f : A → B} {m} (h : Codes f m) (v : B → V) :
    Codes (fun x => v (f x)) m :=
  let ⟨tag,ht⟩ := h
  ⟨tag,fun a b he => congrArg v (ht a b he)⟩

theorem Codes.refine {A B V : Type} {f : A → B} {g : A → V} {m n : ℕ}
    (h : Codes f m)
    (hnext : ∀ y : B, Codes (fun a : {a : A // f a = y} => g a) n) :
    Codes g (m*n) := by
  classical
  obtain ⟨tag,ht⟩ := h
  choose sub hsub using hnext
  let pair (a : A) := (tag a, sub (f a) ⟨a,rfl⟩)
  refine ⟨fun a => finProdFinEquiv (pair a), fun a b e => ?_⟩
  have eqp := finProdFinEquiv.injective e
  have ef := ht a b (congrArg Prod.fst eqp)
  have eqs := congrArg Prod.snd eqp
  dsimp [pair] at eqs
  have hc (y z : B) (p : f b = y) (q : f b = z) (e : y=z) :
      sub y ⟨b,p⟩ = sub z ⟨b,q⟩ := by cases e; rfl
  have hb := hc _ _ ef.symm rfl ef
  exact hsub (f a) ⟨a,rfl⟩ ⟨b,ef.symm⟩ (eqs.trans hb.symm)

theorem codes_steps {A : Type} {B : ℕ → Type} (hist : (j : ℕ) → A → B j) (m r J : ℕ)
    (hzero : Codes (hist 0) m)
    (hstep : ∀ j < J, ∀ y : B j,
      Codes (fun a : {a : A // hist j a = y} => hist (j+1) a) r) :
    Codes (hist J) (m*r^J) := by
  induction J with
  | zero => simpa using hzero
  | succ J ih =>
    simpa [pow_succ, Nat.mul_assoc] using
      (ih fun j hj => hstep j (by omega)).refine (hstep J (by omega))

/-- True trichotomy represented by two binary weak signs. The impossible pair
(false,false) has no effect on the cardinality of the attainable range. -/
def triBit (v : ℝ) : Bool × Bool := (bit v, bit (-v))
theorem triBit_lt {x : ℝ} : (triBit x).1 = false ↔ x < 0 := by simp [triBit,bit]
theorem triBit_eq {x : ℝ} : triBit x = (true,true) ↔ x = 0 := by
  simp [triBit,bit]; constructor <;> intro h
  · exact le_antisymm h.2 h.1
  · subst x; simp
theorem triBit_gt {x : ℝ} : (triBit x).2 = false ↔ 0 < x := by simp [triBit,bit]

theorem ternary_warren_codes (hw : WarrenBound) :
    ∃ C : ℕ, 0 < C ∧ ∀ (P I : Type) [Fintype P] [Fintype I],
      0 < Fintype.card P → 0 < Fintype.card I → ∀ D : ℕ, 0 < D →
      ∀ q : I → MvPolynomial P ℝ, (∀ i, (q i).totalDegree ≤ D) →
      Codes (fun w : P → ℝ => fun i => triBit (eval w (q i)))
        ((C*(2*Fintype.card I)*D)^(C*Fintype.card P)) := by
  classical
  obtain ⟨C,hC,war⟩ := hw
  refine ⟨C,hC,fun P I _ _ hP hI D hD q hq => ?_⟩
  let Q : I × Bool → MvPolynomial P ℝ := fun i => if i.2 then -(q i.1) else q i.1
  have cardI : Fintype.card (I × Bool) = 2*Fintype.card I := by simp [Nat.mul_comm]
  have H := war P (I × Bool) hP (by rw [cardI];omega) D hD Q (fun i => by
    cases hi : i.2 <;> simp [Q,hi,totalDegree_neg,hq])
  rw [cardI] at H
  have eqsets : observed (signs Q) = signSet Q := by
    ext s
    simp only [mem_observed, signSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcode : Codes (signs Q) ((C*(2*Fintype.card I)*D)^(C*Fintype.card P)) := (codes_iff_card _ _).2 (by rw [eqsets]; exact H)
  obtain ⟨tag,ht⟩ := hcode
  refine ⟨tag,fun w v h => ?_⟩
  have e := ht w v h
  funext i
  exact Prod.ext (by simpa [Q,signs,triBit] using congrFun e (i,false))
    (by simpa [Q,signs,triBit] using congrFun e (i,true))

end CWL
