import CWL.PhysicalBlock
import CWL.ResetGateBridge
import Mathlib.Tactic.FinCases

noncomputable section
open MvPolynomial
namespace CWL.Geometry
open CWL
open Classical in
attribute [local instance] propDecidable

def liveGate {L : ℕ} (w : Coord 2 L → ℝ) (x : ℝ) (s t : ℕ) : Vec 2 :=
  affineStep (weights w (s+t)) (run 0 (weights w) (inputTwo x) (s+t))

/-- Counts a prefix through and including its first reset, preserving zero ties. -/
def firstWord {I : Type} {L : ℕ} (x : I → ℝ) (s k : ℕ) (w : Coord 2 L → ℝ) :
    I → Fin k → Fin 2 → Option GateSign :=
  fun i r j => if beforeReset (liveGate w (x i) s) r.val then
    some (gateSign (liveGate w (x i) s r.val j)) else none

theorem absent_means_before {A I E : Type} {L s r : ℕ} (w : A → Coord 2 L → ℝ) (x : I → ℝ)
    (edge : A → ℕ → I → Option E) (v : StateBook I E r) (a : InBook w x s edge r v)
    (i : I) (hi : ¬ oldIn v i) : beforeReset (liveGate (w a.val) (x i) s) r := by
  have hn : groupsFromRecord v.1 i = none := by
    cases e : groupsFromRecord v.1 i with
    | none => rfl
    | some p => exact False.elim (hi (by simp [oldIn,e]))
  have hr := (recentLabel_none _ _).1 ((groupsFromRecord_true w x s edge a.val v a.property i).trans hn)
  intro t ht j
  have hh := hr t ht
  fin_cases j
  · exact of_decide_eq_true hh.1
  · exact of_decide_eq_true hh.2

theorem masks_of_firstWord {A I E : Type} {L s r k : ℕ} (w : A → Coord 2 L → ℝ) (x : I → ℝ)
    (edge : A → ℕ → I → Option E) (v : StateBook I E r) (hr : r<k)
    (f : I → Fin k → Fin 2 → Option GateSign) (hf : ∀ a, firstWord x s k (w a) = f) :
    ∃ m : I → Mask2, ∀ a : InBook w x s edge r v, ∀ i, ¬oldIn v i → 
      actualGateMask (w a.val) (inputTwo (x i)) (s+r) = m i := by
  refine ⟨fun i j => (f i ⟨r,hr⟩ j).getD .zero,?_⟩
  intro a i hi; funext j
  have e := congrFun (congrFun (congrFun (hf a.val) i) ⟨r,hr⟩) j
  simp only [firstWord,absent_means_before w x edge v a i hi,if_true] at e
  exact (congrArg (fun t => t.getD .zero) e)

/-- Embedding the retained subgrid into the original K slots introduces no
choices in the count: unused slots get the zero state polynomial. -/
def extendStates {I : Type} {K L : ℕ} (p : I → Fin K) (z : I → Fin 2 → Poly 2 L) :
    Fin K → Fin 2 → Poly 2 L := fun t =>
  if h : ∃ i, p i=t then z (Classical.choose h) else 0

theorem extendStates_on {I : Type} {K L : ℕ} (p : I → Fin K) (inj : Function.Injective p)
    (z : I → Fin 2 → Poly 2 L) (i : I) : extendStates p z (p i) = z i := by
  have h : ∃ j, p j=p i := ⟨i,rfl⟩
  simp only [extendStates,dif_pos h]
  rw [inj (Classical.choose_spec h)]

theorem extendStates_deg {I : Type} {K L s : ℕ} (p : I → Fin K) (z : I → Fin 2 → Poly 2 L)
    (hz : ∀ i j, (z i j).totalDegree ≤ s) :
    ∀ t j, (extendStates p z t j).totalDegree ≤ s := by
  intro t j
  by_cases h : ∃ i, p i=t
  · simpa [extendStates,h] using hz (Classical.choose h) j
  · simp [extendStates,h]

theorem count_firstWord (hw : WarrenBound) : ∃ C : ℕ, 0<C ∧
    ∀ (I A H : Type) [Fintype I] (K k L s : ℕ) (p : I → Fin K), Function.Injective p → 0<K → s+k≤L → 
    ∀ (geo : A → H) (w : A → Coord 2 L → ℝ) (x : I → ℝ) (y : H × (Fin s → I → Mask2)),
    Codes (fun a : {a // fullHist geo w x s a = y} => firstWord x s k (w a.val))
      ((C*(K*((max 1 k)*(2*2)))*(L+1))^(C*((L+1)*(2*3)))) := by
  classical
  obtain ⟨C,hC,W⟩ := geometry_first_reset_count hw
  refine ⟨C,hC,?_⟩
  intro I A H _ K k L s p inj hK hs geo w x y
  by_cases hk : 0 < k
  · rw [max_eq_right hk]
    obtain ⟨B, hB⟩ := template_of_fullHistory geo w x (d:=s) (by omega) y
    let z (i : I) := branch 0 (B i) (inputTwo (x i)) s
    let z' := extendStates p z
    have zs (i : I) (j : Fin 2) : (z i j).totalDegree ≤ s := branch_degree .. 
    have bound := W K k L s hK hk hs z' (extendStates_deg p z zs)
    let T := (realResetSet (k:=k) z' s).image asGeometryPrefix
    let pull (a : {a // fullHist geo w x s a = y}) := asGeometryPrefix (k:=k) (realResetWord (w a.val) z' s)
    have hh : Codes pull ((C*(K*(k*(2*2)))*(L+1))^(C*((L+1)*(2*3)))) := by
      apply (codes_iff_card ..).2
      apply le_trans (Finset.card_le_card (show observed pull ⊆ T from ?_)) bound
      intro f h
      obtain ⟨a,rfl⟩ := (mem_observed ..).1 h
      apply Finset.mem_image.mpr
      exact ⟨_,by simp [realResetSet],rfl⟩
    have recover (a : {a // fullHist geo w x s a = y}) (i : I) :
        pull a (p i) = firstWord x s k (w a.val) i := by
      funext r j
      rw [show pull a (p i) r j = _ from geometryPrefix_real ..]
      have e : blockGate (w a.val) s (z' (p i)) = liveGate (w a.val) (x i) s := by
        funext t
        dsimp only [z']
        rw [extendStates_on _ inj]
        exact blockGate_from_prefix _ _ _ _ _ (by omega) (hB a i)
      rw [e]; rfl
    exact hh.determines (fun a b hv => funext (fun i => (recover a i).symm.trans ((congrFun hv (p i)).trans (recover b i))))
  · have h0 : k=0 := by omega
    subst k
    refine ⟨fun _ => ⟨0,by have h : 0<K := hK; positivity⟩,?_⟩
    intro a b _; funext i t; exact Fin.elim0 t

#print axioms count_firstWord
end CWL.Geometry
