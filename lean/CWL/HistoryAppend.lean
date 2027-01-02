import CWL.HistoryReadout

noncomputable section
namespace CWL.Geometry
open CWL

/-- Concatenation of prefix labels needs no additional parameter code.
It applies also to the zero-length blocks at the end of a padded schedule. -/
theorem fullHist_append {A I H : Type} {L : ℕ} (geo : A → H)
    (w : A → Coord 2 L → ℝ) (x : I → ℝ) (s r : ℕ) {a b : A}
    (pre : fullHist geo w x s a = fullHist geo w x s b)
    (win : ∀ t < r, ∀ i,
      actualGateMask (w a) (inputTwo (x i)) (s+t) = actualGateMask (w b) (inputTwo (x i)) (s+t)) :
    fullHist geo w x (s+r) a = fullHist geo w x (s+r) b := by
  apply Prod.ext
  · exact congrArg (fun v : H × (Fin s→I→Mask2) => v.1) pre
  · funext k i
    by_cases h : k.val < s
    · exact congrFun (congrFun (congrArg Prod.snd pre) ⟨k.val,h⟩) i
    · have hkr : k.val-s < r := by have := k.isLt; omega
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using win _ hkr i

theorem codes_end_of_block {A I H E : Type} {L : ℕ} (geo : A → H)
    (w : A → Coord 2 L → ℝ) (x : I → ℝ) (s r m : ℕ)
    (fixed : ∀ a b, fullHist geo w x s a = fullHist geo w x s b)
    (edge : A → ℕ → I → Option E)
    (h : Codes (blockHistory (fun a t i => actualGateMask (w a) (inputTwo (x i)) (s+t)) edge r) m) :
    Codes (fullHist geo w x (s+r)) m := by
  apply h.determines
  intro a b e
  apply fullHist_append geo w x s r (fixed a b)
  intro t ht i
  exact congrFun (congrFun (congrArg Prod.fst e) ⟨t,ht⟩) i

def strictGateBit (t : GateSign) := match t with | .pos => true | _ => false

theorem strictBit_real (v : ℝ) : strictGateBit (gateSign v) = decide (0 < v) := by
  rcases lt_trichotomy v 0 with h|h|h
  · simp [strictGateBit,gateSign,h,not_lt.mpr h.le]
  · subst v; simp [strictGateBit,gateSign]
  · simp [strictGateBit,gateSign,not_lt.mpr h.le,ne_of_gt h,h]

/-- The group can be computed from the ACTUAL mask-history record alone;
there is no extra sample-wise assignment cost. -/
def groupsFromRecord {I : Type} {r : ℕ} (record : Fin r → I → Mask2) (i : I) :=
  recentLabel (fun k j => if h : k < r then strictGateBit (record ⟨k,h⟩ i j) else false) r

theorem groupsFromRecord_true {A I E : Type} {L r : ℕ} (w : A → Coord 2 L → ℝ)
    (x : I → ℝ) (s : ℕ) (edge : A → ℕ → I → Option E) (a : A)
    (v : (Fin r → I → Mask2) × (I → Option E))
    (h : blockHistory (fun a t i => actualGateMask (w a) (inputTwo (x i)) (s+t)) edge r a = v)
    (i : I) :
    recentLabel (realBlockMask (w a) (inputTwo (x i)) s) r = groupsFromRecord v.1 i := by
  apply recentLabel_congr
  intro k hk
  have he := congrFun (congrFun (congrArg Prod.fst h) ⟨k,hk⟩) i
  funext j
  simp only [hk,dif_pos]
  rw [← congrFun he j]; exact (strictBit_real _).symm

end CWL.Geometry
