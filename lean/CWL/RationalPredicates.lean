import Mathlib

/-! Polynomial sign certificates for every crossing or masked-image comparison
in the arrangement catalogue. Poles are tested separately, never counted as
geometric intersections. All degree estimates are absolute linear bounds. -/
noncomputable section
namespace CWL.Geometry
open MvPolynomial
variable {σ : Type*}
abbrev P (σ : Type*) := MvPolynomial σ ℝ
abbrev P2 (σ : Type*) := Fin 2 → P σ

structure PWire (σ : Type*) where
  base : P2 σ
  dir : P2 σ

structure HomPoint (σ : Type*) where
  num : P2 σ
  den : P σ

def P2.degreeLE (v : P2 σ) (d : ℕ) := ∀ i, (v i).totalDegree ≤ d

def PWire.degreeLE (w : PWire σ) (d : ℕ) := w.base.degreeLE d ∧ w.dir.degreeLE d

def HomPoint.degreeLE (v : HomPoint σ) (d : ℕ) :=
  v.num.degreeLE d ∧ v.den.totalDegree ≤ d

def pCross (v w : P2 σ) := v 0*w 1-v 1*w 0

def subP2 (v w : P2 σ) : P2 σ := fun j => v j - w j

theorem pCross_degree {v w : P2 σ} {a b : ℕ} (hv : v.degreeLE a) (hw : w.degreeLE b) :
    (pCross v w).totalDegree ≤ a+b := by
  apply (totalDegree_sub ..).trans
  exact max_le ((totalDegree_mul ..).trans (Nat.add_le_add (hv _) (hw _)))
    ((totalDegree_mul ..).trans (Nat.add_le_add (hv _) (hw _)))

theorem subP2_degree {v w : P2 σ} {d : ℕ} (hv : v.degreeLE d) (hw : w.degreeLE d) :
    (subP2 v w).degreeLE d := fun j => (totalDegree_sub ..).trans (max_le (hv j) (hw j))

def pDen (e f : PWire σ) := pCross e.dir f.dir
def pNum (e f : PWire σ) := pCross (subP2 f.base e.base) f.dir

def homOfCross (e f : PWire σ) : HomPoint σ :=
  ⟨fun j => e.base j*pDen e f+e.dir j*pNum e f, pDen e f⟩

theorem homOfCross_degree {e f : PWire σ} {d : ℕ} (he : e.degreeLE d) (hf : f.degreeLE d) :
    (homOfCross e f).degreeLE (3*d) := by
  have hD : (pDen e f).totalDegree ≤ d+d := pCross_degree he.2 hf.2
  have hN : (pNum e f).totalDegree ≤ d+d := pCross_degree (subP2_degree hf.1 he.1) hf.2
  constructor
  · intro j
    apply (totalDegree_add ..).trans
    apply max_le
    · apply (totalDegree_mul ..).trans; have := he.1 j; omega
    · apply (totalDegree_mul ..).trans; have := he.2 j; omega
  · change (pDen e f).totalDegree ≤ _; omega

def HomPoint.value (w : σ → ℝ) (p : HomPoint σ) (j : Fin 2) : ℝ :=
  MvPolynomial.eval w (p.num j) / MvPolynomial.eval w p.den

/-- Multiply a coordinate difference by the square of the two denominators
together. One polynomial then supplies *all three* comparison signs. -/
def orderTest (p q : HomPoint σ) (j : Fin 2) : P σ :=
  (p.num j*q.den - q.num j*p.den)*(p.den*q.den)

theorem orderTest_degree {p q : HomPoint σ} {d e : ℕ}
    (hp : p.degreeLE d) (hq : q.degreeLE e) (j : Fin 2) :
    (orderTest p q j).totalDegree ≤ 2*(d+e) := by
  have h₁ := (totalDegree_mul (p.num j) q.den).trans (Nat.add_le_add (hp.1 j) hq.2)
  have h₂ := (totalDegree_mul (q.num j) p.den).trans (Nat.add_le_add (hq.1 j) hp.2)
  have h₃ := (totalDegree_mul p.den q.den).trans (Nat.add_le_add hp.2 hq.2)
  have h₄ := totalDegree_sub (p.num j*q.den) (q.num j*p.den)
  apply (totalDegree_mul ..).trans
  omega

theorem orderTest_eval (w : σ → ℝ) (p q : HomPoint σ) (j : Fin 2)
    (hp : MvPolynomial.eval w p.den ≠ 0) (hq : MvPolynomial.eval w q.den ≠ 0) :
    MvPolynomial.eval w (orderTest p q j) =
      (p.value w j-q.value w j)*(MvPolynomial.eval w p.den * MvPolynomial.eval w q.den)^2 := by
  simp only [orderTest, HomPoint.value, map_mul, map_sub]
  field_simp [hp,hq] <;> ring

/-- The common-denominator test implements the exact coordinate order,
allowing negative nonzero denominators. -/
theorem orderTest_correct (w : σ → ℝ) (p q : HomPoint σ) (j : Fin 2)
    (hp : MvPolynomial.eval w p.den ≠ 0) (hq : MvPolynomial.eval w q.den ≠ 0) :
    (MvPolynomial.eval w (orderTest p q j) < 0 ↔ p.value w j < q.value w j) ∧
    (MvPolynomial.eval w (orderTest p q j) = 0 ↔ p.value w j = q.value w j) := by
  rw [orderTest_eval w p q j hp hq]
  have hs : 0 < (MvPolynomial.eval w p.den * MvPolynomial.eval w q.den)^2 :=
    sq_pos_of_ne_zero (mul_ne_zero hp hq)
  constructor
  · simp [mul_neg_iff, hs,not_lt.mpr hs.le,sub_neg]
  · simp [ne_of_gt hs,sub_eq_zero]

#print axioms homOfCross_degree
#print axioms orderTest_correct
end CWL.Geometry
