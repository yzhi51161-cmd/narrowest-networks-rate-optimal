import CWL.ActualLayerCodes
import CWL.OutputHistory
import CWL.BlockGrowth

noncomputable section
namespace CWL.Geometry
open CWL

def gateWeak (s : GateSign) := match s with | .neg => false | _ => true

theorem weak_of_gate (z : ℝ) : gateWeak (gateSign z) = bit z := by
  by_cases h : z < 0
  · simp [gateWeak,gateSign,h,bit,not_le.mpr h]
  · by_cases e : z=0 <;> simp [gateWeak,gateSign,h,e,bit, le_of_not_gt h]

def boundary (L k j : ℕ) := min L (j*k)
def span (L k j : ℕ) := boundary L k (j+1)-boundary L k j

theorem boundary_zero (L k : ℕ) : boundary L k 0 = 0 := by simp [boundary]
theorem boundary_le (L k j : ℕ) : boundary L k j ≤ L := Nat.min_le_left .. 

theorem boundary_step (L k j : ℕ) : boundary L k j + span L k j = boundary L k (j+1) := by
  let u := Nat.mul_le_mul_right k (Nat.le_succ j)
  exact Nat.add_sub_of_le (min_le_min_left L u)

theorem span_le (L k j : ℕ) : span L k j ≤ k := by
  simp only [span,boundary,Nat.succ_mul]
  omega

theorem last_boundary {L M : ℕ} (h : L ≤ M^4) : boundary L (M^2) (M^2) = L := by
  simp only [boundary, ← Nat.pow_add]
  exact min_eq_left h

def fullHist {A I H : Type} {L : ℕ} (geo : A → H)
    (w : A → Coord 2 L → ℝ) (x : I → ℝ) (t : ℕ) (a : A) :
    H × (Fin t → I → Mask2) := (geo a,fun r i => actualGateMask (w a) (inputTwo (x i)) r.val)

theorem initialHistory {A I H : Type} {L m : ℕ} (geo : A → H)
    (w : A → Coord 2 L → ℝ) (x : I → ℝ) (h : Codes geo m) :
    Codes (fullHist geo w x 0) m := by
  apply h.determines
  intro a b e
  exact Prod.ext e (by funext r; exact Fin.elim0 r)

theorem template_of_fullHistory {A I H : Type} {L d : ℕ} (geo : A → H)
    (w : A → Coord 2 L → ℝ) (x : I → ℝ) (hd : d ≤ L)
    (y : H × (Fin d→I→Mask2)) :
    ∃ B : I → Mask 2 L, ∀ a : {a // fullHist geo w x d a = y}, ∀ i k, k < d →
      ∀ j, maskAt (B i) k j = maskAt (traceMask 0 (w a.val) (inputTwo (x i))) k j := by
  let B (i : I) (t : Fin L) (j : Fin 2) :=
    if h : t.val < d then gateWeak (y.2 ⟨t.val,h⟩ i j) else false
  refine ⟨B,?_⟩
  intro a i k hk j
  have mem := congrFun (congrFun (congrFun (congrArg Prod.snd a.property) ⟨k,hk⟩) i) j
  change actualGateMask (w a.val) (inputTwo (x i)) k j = _ at mem
  simp only [maskAt, show k < L by omega,dif_pos,B,hk,traceMask]
  rw [← mem]; exact weak_of_gate _

theorem history_readout_codes (hw : WarrenBound) :
    ∃ c : ℕ, 0 < c ∧ ∀ (I A H : Type) [Fintype I], ∀ L
      (geo : A → H) (w : A → Coord 2 L → ℝ) (x thresh : I → ℝ)
      (v : H × (Fin L→I→Mask2)),
      Codes (fun a : {a // fullHist geo w x L a = v} =>
        fun i => decide (thresh i ≤ scalarTwo (w a.val) (x i)))
        ((c*max 1 (Fintype.card I)*(L+1))^(c*(6*(L+1)))) := by
  obtain ⟨c,hc,last⟩ := last_readout_codes hw
  refine ⟨c,hc,fun I A H _ L geo w x thresh v => ?_⟩
  obtain ⟨B,hB⟩ := template_of_fullHistory geo w x (le_refl L) v
  exact last I {a // fullHist geo w x L a = v} L (fun a => w a.val) x thresh B hB

end CWL.Geometry
