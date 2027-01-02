import CWL.ProjectedLines
import CWL.SegmentContact

/-! Low-degree incidence tests for the vertices / supports in the global
geometric history. Coordinate comparisons decide membership in a collinear
closed edge once line incidence has been established. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*}

theorem line_incidence_iff (e : Wire 2) (p : V 2) (hne : e.dir ≠ 0) :
    (∃ t : ℝ, e.atParam t = p) ↔ cross (p-e.base) e.dir = 0 := by
  constructor
  · rintro ⟨t,rfl⟩; simp [cross, Wire.atParam_coord]; ring
  · intro h
    let q : Wire 2 := ⟨0,p-e.base⟩
    obtain ⟨t,ht⟩ := parallel_direction (e := q) hne h
    refine ⟨t,?_⟩
    funext j; have eq := congrFun ht j
    change p j-e.base j = t*e.dir j at eq
    change t*e.dir j+e.base j = p j
    linarith

def incTest (p : HomPoint σ) (e : PWire σ) : P σ :=
  pCross (fun j => p.num j - p.den*e.base j) e.dir

theorem incTest_degree {p : HomPoint σ} {e : PWire σ} {d h : ℕ}
    (hp : p.degreeLE h) (he : e.degreeLE d) : (incTest p e).totalDegree ≤ h+2*d := by
  have h' : P2.degreeLE (fun j => p.num j - p.den*e.base j) (h+d) := by
    intro j
    apply (totalDegree_sub ..).trans
    exact max_le ((hp.1 j).trans (Nat.le_add_right ..))
      ((totalDegree_mul ..).trans (Nat.add_le_add hp.2 (he.1 j)))
  exact (pCross_degree h' he.2).trans (by omega)

theorem incTest_eval (w : σ→ℝ) (p : HomPoint σ) (e : PWire σ) (hd : eval w p.den ≠ 0) :
    eval w (incTest p e) =
      eval w p.den * cross (p.value w-(e.evaluate w).base) (e.evaluate w).dir := by
  simp [incTest,pCross,cross,HomPoint.value,PWire.evaluate]
  field_simp [hd] <;> ring

theorem incTest_correct (w : σ→ℝ) (p : HomPoint σ) (e : PWire σ) (hd : eval w p.den ≠ 0)
    (hne : (e.evaluate w).dir ≠ 0) :
    eval w (incTest p e) = 0 ↔ ∃ t : ℝ, (e.evaluate w).atParam t = p.value w := by
  rw [incTest_eval _ _ _ hd,line_incidence_iff _ _ hne]; simp [hd]

#print axioms incTest_correct
end CWL.Geometry
