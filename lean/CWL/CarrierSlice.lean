import CWL.HistoryBridge
import CWL.ActualLayerCodes

/-! The last-reset support is an actual catalogued polynomial line,
independently of the real parameters realizing a history. -/
noncomputable section
namespace CWL.Geometry
open CWL
theorem carrierAt_mem (L s r : ℕ) (t : Fin r) (j : Fin 2) :
    carrierAt L s r t j ∈ lineCatalog L (s+r) := by
  induction r with
  | zero => exact Fin.elim0 t
  | succ r ih =>
    refine Fin.lastCases ?_ (fun i => ?_) t
    · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,by simp [carrierAt]⟩)
    · apply List.mem_append_left
      refine List.mem_map.mpr ⟨_,ih i,?_⟩
      simp [carrierAt]
theorem carrierAt_global (L s r : ℕ) (t : Fin r) (j : Fin 2) :
    ∃ q : Fin (2*(s+r)+1), globalWire L (s+r) q = carrierAt L s r t j := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (carrierAt_mem L s r t j)
  exact ⟨⟨i.val,by simpa only [←lineCatalog_size L (s+r)] using i.isLt⟩,hi⟩

def carrierID (L s r : ℕ) (t : Fin r × Fin 2) : Fin (2*(s+r)+1) :=
  Classical.choose (carrierAt_global L s r t.1 t.2)

theorem carrierID_eq (L s r : ℕ) (t : Fin r × Fin 2) :
    globalWire L (s+r) (carrierID L s r t) = carrierAt L s r t.1 t.2 :=
  Classical.choose_spec (carrierAt_global L s r t.1 t.2)

theorem history_pivot {L : ℕ} {a b : Coord 2 L → ℝ} (eq : historyCode a = historyCode b)
    (s r : ℕ) (hd : s+r≤L) (g : Fin r × Fin 2) :
    pivot (blockWire a s r g) = pivot (blockWire b s r g) := by
  let d : Fin (L+1) := ⟨s+r,by omega⟩
  have hh := (stage_direction_sign (history_stage_agree eq d) (.inl (carrierID L s r g)) 0).eq_zero
  change (MvPolynomial.eval a ((globalWire L (s+r) (carrierID L s r g)).dir 0) = 0 ↔
    MvPolynomial.eval b ((globalWire L (s+r) (carrierID L s r g)).dir 0) = 0) at hh
  rw [carrierID_eq] at hh
  unfold pivot
  have he : (blockWire a s r g).dir 0=0 ↔ (blockWire b s r g).dir 0=0 := hh
  simp only [he]

#print axioms carrierAt_global
#print axioms history_pivot
end CWL.Geometry
