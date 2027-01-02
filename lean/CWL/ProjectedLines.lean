import CWL.RationalPredicates
import CWL.Geometry
import CWL.CanonicalTwo

/-! Polynomial coordinates for the canonical carrier lines of the actual
two-dimensional parameterized ReLU recurrence. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial

def PWire.evaluate (e : PWire σ) (w : σ → ℝ) : Wire 2 :=
  ⟨fun j => eval w (e.base j),fun j => eval w (e.dir j)⟩

def projectedStep {L} (k : ℕ) (e : PWire (Coord 2 L)) : PWire (Coord 2 L) :=
  ⟨CWL.polyAffine k e.base,fun j => ∑ r, X (tick L k,j,some r)*e.dir r⟩

theorem projectedStep_degree {L d} (k : ℕ) {e : PWire (Coord 2 L)} (he : e.degreeLE d) :
    (projectedStep k e).degreeLE (d+1) := by
  constructor
  · exact fun j => CWL.polyAffine_degree k e.base j he.1
  · intro j
    apply totalDegree_finsetSum_le
    intro r _
    apply (totalDegree_mul ..).trans
    simp only [totalDegree_X]; have := he.2 r; omega

theorem projectedStep_eval {L} (w : Coord 2 L → ℝ) (k : ℕ) (e : PWire (Coord 2 L)) (t : ℝ) :
    ((projectedStep k e).evaluate w).atParam t =
    affineStep (weights w k) ((e.evaluate w).atParam t) := by
  funext j
  simp only [Wire.atParam_coord, PWire.evaluate, projectedStep, eval_polyAffine, map_add,
    map_mul, eval_X, affineStep, weights, Fin.sum_univ_two]
  ring

def polyAxis (σ : Type*) (j : Fin 2) : PWire σ :=
  ⟨fun _ => 0,fun k => if k=j then 1 else 0⟩

theorem polyAxis_degree (σ : Type*) (j : Fin 2) : (polyAxis σ j).degreeLE 0 := by
  constructor
  · intro k; simp [polyAxis]
  · intro k; by_cases e : k=j <;> simp [polyAxis,e]

theorem polyAxis_eval (w : σ→ℝ) (j : Fin 2) : (polyAxis σ j).evaluate w = axis j := by
  unfold PWire.evaluate polyAxis axis
  congr 1
  · funext k; simp

/-- The first coordinate axis is the canonical two-channel scalar embedding. -/
def polyInput (σ : Type*) : PWire σ := polyAxis σ 0

def lineCatalog (L : ℕ) : ℕ → List (PWire (Coord 2 L))
  | 0 => [polyInput _]
  | d+1 => (lineCatalog L d).map (projectedStep d) ++ List.ofFn (polyAxis (Coord 2 L))

theorem lineCatalog_size (L d : ℕ) : (lineCatalog L d).length = 2*d+1 := by
  induction d with
  | zero => simp [lineCatalog]
  | succ d ih => simp [lineCatalog,ih]; omega

theorem lineCatalog_degree {L d} {e : PWire (Coord 2 L)} (he : e ∈ lineCatalog L d) :
    e.degreeLE d := by
  induction d generalizing e with
  | zero =>
    simp only [lineCatalog,List.mem_singleton] at he; subst e
    exact polyAxis_degree _ 0
  | succ d ih =>
    simp only [lineCatalog,List.mem_append,List.mem_map,List.mem_ofFn] at he
    rcases he with ⟨q,hq,rfl⟩ | ⟨j,rfl⟩
    · exact projectedStep_degree d (ih hq)
    · obtain ⟨h₁,h₂⟩ := polyAxis_degree (Coord 2 L) j
      exact ⟨fun i => (h₁ i).trans (Nat.zero_le _),fun i => (h₂ i).trans (Nat.zero_le _)⟩

/-- No choices of gates are assumed: every true state is on a catalogue
line, with its line parameters polynomial in the global weights. -/
theorem run_on_catalog {L} (w : Coord 2 L → ℝ) (x : ℝ) (d : ℕ) :
    ∃ e ∈ lineCatalog L d, ∃ t : ℝ,
      (e.evaluate w).atParam t = CWL.run 0 (weights w) (CWL.inputTwo x) d := by
  induction d with
  | zero =>
    refine ⟨polyInput _,by simp [lineCatalog],x,?_⟩
    funext j; by_cases h : j=0 <;> simp [CWL.run, polyInput, polyAxis_eval,CWL.inputTwo,axis,Wire.atParam_coord,h]
  | succ d ih =>
    obtain ⟨e,he,t,het⟩ := ih
    change ∃ q ∈ lineCatalog L (d+1), ∃ s : ℝ, _ =
      act 0 (affineStep (weights w d) (CWL.run 0 (weights w) (CWL.inputTwo x) d))
    rw [← het]
    let y := affineStep (weights w d) ((e.evaluate w).atParam t)
    rcases relu_or_axis (le_refl 2) y with hfull | ⟨j,s,haxis⟩
    · refine ⟨projectedStep d e,?_,t,?_⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem he)
      · exact (projectedStep_eval _ _ _ _).trans hfull.symm
    · refine ⟨polyAxis _ j,?_,s,?_⟩
      · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
      · rw [polyAxis_eval]; exact haxis

theorem homOfCross_value (w : σ→ℝ) (e f : PWire σ) {s t : ℝ}
    (hD : eval w (pDen e f) ≠ 0)
    (hX : (e.evaluate w).atParam s = (f.evaluate w).atParam t) (j : Fin 2) :
    (homOfCross e f).value w j = (e.evaluate w).atParam s j := by
  have hD' : eval w (pDen e f) = crossDen (e.evaluate w) (f.evaluate w) := by
    simp [pDen,pCross,crossDen,cross,PWire.evaluate]
  have hN' : eval w (pNum e f) = crossNum (e.evaluate w) (f.evaluate w) := by
    simp [pNum,pCross,subP2,crossNum,cross,PWire.evaluate]
  have hs := Wire.crossing_parameter hX (hD' ▸ hD)
  rw [← hN',← hD'] at hs
  simp only [HomPoint.value,homOfCross, map_add,map_mul,Wire.atParam_coord,PWire.evaluate]
  rw [hs]; field_simp [hD]; ring

#print axioms lineCatalog_degree
#print axioms run_on_catalog
#print axioms homOfCross_value
end CWL.Geometry
