import CWL.HistoryBook
import CWL.GenericHistoryBudget

/-! History code counts via the single Warren premise. Both q and -q are
listed, so weak signs distinguish all three exact comparisons. -/
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace CWL.Geometry
open MvPolynomial Finset

def signedHistoryPoly {L : ℕ} (E : EndpointMask L) (k : HistoryIndex L × Bool) : CWL.Poly 2 L :=
  if k.2 then historyPoly E k.1 else -(historyPoly E k.1)

theorem signedHistory_degree {L} (E : EndpointMask L) (k : HistoryIndex L × Bool) :
    (signedHistoryPoly E k).totalDegree ≤ 12*L+16 := by
  unfold signedHistoryPoly
  split
  · exact history_degree E k.1
  · simpa using history_degree E k.1

def endpointMask {L} (w : CWL.Coord 2 L → ℝ) : EndpointMask L :=
  fun i => CWL.traceMask 0 w (CWL.inputTwo (i.val:ℝ))

def historyCode {L} (w : CWL.Coord 2 L → ℝ) :
    EndpointMask L × (HistoryIndex L × Bool → Bool) :=
  (endpointMask w,CWL.signs (signedHistoryPoly (endpointMask w)) w)

def historyCodes (L : ℕ) : Finset (EndpointMask L × (HistoryIndex L × Bool → Bool)) :=
  conditionedSigns (signedHistoryPoly (L:=L))

theorem historyCode_mem {L} (w : CWL.Coord 2 L → ℝ) :
    historyCode w ∈ historyCodes L :=
  conditionedSigns_mem (signedHistoryPoly (L:=L)) (endpointMask w) w

/-- Identical complete history codes give both weak signs for each polynomial.
Thus no equality test can be lost by using the binary form of Warren. -/
theorem history_same_signs {L} {w v : CWL.Coord 2 L → ℝ}
    (h : historyCode w = historyCode v) (k : HistoryIndex L) :
    (0 ≤ eval w (historyPoly (endpointMask w) k) ↔
      0 ≤ eval v (historyPoly (endpointMask w) k)) ∧
    (eval w (historyPoly (endpointMask w) k) ≤ 0 ↔
      eval v (historyPoly (endpointMask w) k) ≤ 0) := by
  have he := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  change endpointMask w = endpointMask v at he
  change CWL.signs (signedHistoryPoly (endpointMask w)) w =
    CWL.signs (signedHistoryPoly (endpointMask v)) v at hs
  rw [← he] at hs
  have h₁ := congrFun hs (k,true)
  have h₂ := congrFun hs (k,false)
  simp [CWL.signs,CWL.bit,signedHistoryPoly] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem signedHistory_count_le (L : ℕ) :
    Fintype.card (HistoryIndex L × Bool) ≤ 131072*(L+2)^5 := by
  rw [Fintype.card_prod,Fintype.card_bool]
  calc
    _ ≤ (65536*(L+2)^5)*2 := Nat.mul_le_mul_right 2 (history_count L)
    _ = _ := by ring

theorem signedHistory_nonempty (L : ℕ) : 0 < Fintype.card (HistoryIndex L × Bool) := by
  let a : HistoryIndex L := ⟨⟨0,by omega⟩,Sum.inl (Sum.inl (Sum.inl 0))⟩
  exact Fintype.card_pos_iff.mpr ⟨(a,true)⟩

/-- The history part, including the two endpoint mask histories, is absorbed
in one absolute G times M^4 in the block-count budget. This counts the
complete finite catalogue, not an assumed number of arrangement types. -/
theorem history_sign_budget (hw : CWL.WarrenBound) :
    ∃ G : ℕ, ∀ M K L : ℕ, 0<M → L≤M^4 →
      (historyCodes L).card ≤ (K+M^4+2)^(G*M^4) := by
  obtain ⟨G,hG⟩ := conditionedSigns_budget hw
  refine ⟨G,?_⟩
  intro M K L hM hL
  have hP : Fintype.card (CWL.Coord 2 L) = 6*(L+1) := by simp [CWL.Coord]; ring
  exact hG M K L (EndpointMask L) (HistoryIndex L × Bool) (CWL.Coord 2 L) hM hL
    (endpoint_count L).le (signedHistory_nonempty L) (signedHistory_count_le L)
    (by rw [hP]; positivity) hP.le (signedHistoryPoly (L:=L)) signedHistory_degree

#print axioms history_same_signs
#print axioms history_sign_budget
end CWL.Geometry
