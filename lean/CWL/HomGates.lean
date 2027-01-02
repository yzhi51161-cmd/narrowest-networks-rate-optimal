import CWL.RationalPredicates

/-! Gate hyperplane intersections and masked images in the parameter-polynomial
catalogue. All rows are arbitrary affine rows, not assumed nonsingular. -/
noncomputable section
namespace CWL.Geometry
open MvPolynomial
variable {σ : Type*}

structure PRow (σ : Type*) where
  weight : P2 σ
  bias : P σ

def PRow.degreeLE (a : PRow σ) (d : ℕ) := a.weight.degreeLE d ∧ a.bias.totalDegree ≤ d

def dotP (a b : P2 σ) := a 0*b 0+a 1*b 1

theorem dotP_degree {a b : P2 σ} {d e : ℕ} (ha : a.degreeLE d) (hb : b.degreeLE e) :
    (dotP a b).totalDegree ≤ d+e :=
  (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add (ha _) (hb _)))
    ((totalDegree_mul ..).trans (Nat.add_le_add (ha _) (hb _))))

def PRow.apply (a : PRow σ) (w : σ→ℝ) (v : Fin 2→ℝ) :=
  eval w a.bias+eval w (a.weight 0)*v 0+eval w (a.weight 1)*v 1

def homGateNum (a : PRow σ) (p : HomPoint σ) :=
  a.bias*p.den+dotP a.weight p.num

def gateImage (rows : Fin 2→PRow σ) (p : HomPoint σ) (m : Fin 2→Bool) : HomPoint σ :=
  ⟨fun j => if m j then homGateNum (rows j) p else 0,p.den⟩

theorem gateImage_degree {rows : Fin 2→PRow σ} {p : HomPoint σ} {d g : ℕ}
    (hr : ∀ j, (rows j).degreeLE g) (hp : p.degreeLE d) (m) :
    (gateImage rows p m).degreeLE (g+d) := by
  constructor
  · intro j
    change (if m j then homGateNum (rows j) p else 0).totalDegree ≤ _
    split
    · apply (totalDegree_add ..).trans
      exact max_le ((totalDegree_mul ..).trans (Nat.add_le_add (hr j).2 hp.2))
        (dotP_degree (hr j).1 hp.1)
    · simp
  · exact hp.2.trans (Nat.le_add_left _ _)

theorem gateImage_correct (w : σ→ℝ) (rows : Fin 2→PRow σ) (p : HomPoint σ)
    (hd : eval w p.den ≠ 0) (m : Fin 2→Bool) (j : Fin 2) :
    (gateImage rows p m).value w j =
      if m j then (rows j).apply w (p.value w) else 0 := by
  by_cases h : m j = true <;> simp [gateImage, HomPoint.value, h, homGateNum, dotP, PRow.apply]
  field_simp [hd] <;> ring

def cutDen (a : PRow σ) (e : PWire σ) := dotP a.weight e.dir
def cutBase (a : PRow σ) (e : PWire σ) := dotP a.weight e.base + a.bias

def gateCut (a : PRow σ) (e : PWire σ) : HomPoint σ :=
  ⟨fun j => e.base j*cutDen a e - e.dir j*cutBase a e, cutDen a e⟩

theorem gateCut_degree {a : PRow σ} {e : PWire σ} {g d : ℕ}
    (ha : a.degreeLE g) (he : e.degreeLE d) : (gateCut a e).degreeLE (g+2*d) := by
  have hD : (cutDen a e).totalDegree ≤ g+d := dotP_degree ha.1 he.2
  have hB : (cutBase a e).totalDegree ≤ g+d :=
    (totalDegree_add ..).trans (max_le (dotP_degree ha.1 he.1) (ha.2.trans (Nat.le_add_right ..)))
  constructor
  · intro j
    apply (totalDegree_sub ..).trans
    apply max_le
    · apply (totalDegree_mul ..).trans; have := he.1 j; omega
    · apply (totalDegree_mul ..).trans; have := he.2 j; omega
  · exact hD.trans (by omega)

def lineAt (w : σ→ℝ) (e : PWire σ) (s : ℝ) (j : Fin 2) :=
  eval w (e.base j)+s*eval w (e.dir j)

theorem gate_on_line (w : σ→ℝ) (a : PRow σ) (e : PWire σ) (s : ℝ) :
    a.apply w (lineAt w e s) = eval w (cutBase a e)+s*eval w (cutDen a e) := by
  simp [PRow.apply, lineAt,cutBase,cutDen,dotP]; ring

theorem gateCut_correct (w : σ→ℝ) (a : PRow σ) (e : PWire σ)
    (hd : eval w (cutDen a e) ≠ 0) {s : ℝ} (h : a.apply w (lineAt w e s) = 0) (j : Fin 2) :
    (gateCut a e).value w j = lineAt w e s j := by
  rw [gate_on_line] at h
  have hs : s*eval w (cutDen a e) = -eval w (cutBase a e) := by linarith
  simp only [gateCut,HomPoint.value,map_sub,map_mul,lineAt]
  apply (div_eq_iff hd).2
  linear_combination -(eval w (e.dir j))*hs

#print axioms gateImage_correct
#print axioms gateCut_correct
end CWL.Geometry
