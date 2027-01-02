import CWL.LayoutTransport
import CWL.FirstResetExtract
import CWL.BlockBudget
import CWL.HistoryBudget

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
noncomputable section
namespace CWL.Geometry
open CWL

/-- All conditional dependence in one *true* sample block. Neither the
first-reset edge nor the updated geometry history is a free choice. -/
theorem window_after_reset {A I H E : Type} [Fintype I] {L K : ℕ}
    (geo : A → H) (w : A → Coord 2 L → ℝ) (x : I → ℝ) (pid : I → Fin K)
    (inj : Function.Injective pid) (F : EdgeTransport (E:=E) geo w x)
    (s k : ℕ) (hk : s+k≤L) (y : H × (Fin s → I → Mask2))
    (z : I → Fin k → Fin 2 → Option GateSign)
    (layout : ∀ r < k, ∀ h v, (∃ a, HistGeo F s r h v a) → Nonempty (LayoutAt pid F s r h v)) :
    Codes (fun a : {b : {a // fullHist geo w x s a = y} // firstWord x s k (w b.val) = z} =>
      fullHist geo w x (s+k) a.val.val) ((4*(K+1))^(4*k^2)) := by
  apply physical_from_layout pid inj F s k hk (fun a : {b : {a // fullHist geo w x s a = y} // firstWord x s k (w b.val) = z} => a.val.val)
  · exact fun a b => a.val.property.trans b.val.property.symm
  · exact layout
  · intro r hr v
    exact masks_of_firstWord _ x _ v hr z (fun a => a.property)

theorem readoutBudget {I : Type} [Fintype I] (c M K L : ℕ) (hc : 0<c) (hM : 0<M)
    (hK : 0<K) (hL : L≤M^4) (pid : I → Fin K) (inj : Function.Injective pid) :
    (c*max 1 (Fintype.card I)*(L+1))^(c*(6*(L+1))) ≤
      (K+M^4+2)^((12*c*(c+5))*M^4) := by
  have h := (firstReset_and_cuts_budget c 4 M K L 1 hc hK hM hL (Nat.one_le_pow 2 _ hM)).1
  have ht : Fintype.card I ≤ K := by simpa using Fintype.card_le_of_injective pid inj
  have hu : max 1 (Fintype.card I) ≤ K*(1*(2*2)) := by omega
  rw [Nat.mul_comm 6 (L+1)]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c hu)) _).trans h

/-- Converts the actual global geometric frame and its physical edge-order
properties to the required uniform trace-cardinality bound. Prefix Warren
costs, all rank cuts, and the last readout are proved here, not hypothesized. -/
theorem geometric_entropy (hw : WarrenBound) :
    ∃ C : ℕ, ∀ (A I E : Type) [Fintype I] (M K L : ℕ), 0<M → 0<K → L≤M^4 →
      ∀ (w : A → Coord 2 L → ℝ) (x threshold : I → ℝ) (pid : I → Fin K),
      Function.Injective pid →
      ∀ F : EdgeTransport (E:=E) (fun a => historyCode (w a)) w x,
      (∀ s r, s+r<L → ∀ h v, (∃ a, HistGeo F s r h v a) → Nonempty (LayoutAt pid F s r h v)) →
      Codes (fun a i => decide (threshold i ≤ scalarTwo (w a) (x i))) ((K+M^4+2)^(C*M^6)) := by
  classical
  obtain ⟨G,hG⟩ := history_sign_budget hw
  obtain ⟨R,hR,rst⟩ := count_firstWord hw
  obtain ⟨T,hT,read⟩ := history_readout_codes hw
  let CR := 12*R*(R+5)
  let CT := 12*T*(T+5)
  let C := G+CR+CT+12
  refine ⟨4*C,?_⟩
  intro A I E _ M K L hm hk hl w x thresh pid inj F lay
  let geo (a : A) := historyCode (w a)
  let B := K+M^4+2
  let d (j : ℕ) := boundary L (M^2) j
  let hist (j : ℕ) := fullHist geo w x (d j)
  have bp : 0<B := by dsimp [B]; omega
  have up {D : ℕ} (h : D≤C) : B^(D*M^4) ≤ B^(C*M^4) :=
    Nat.pow_le_pow_right bp (Nat.mul_le_mul_right _ h)
  have pre : Codes geo (B^(G*M^4)) := by
    apply (codes_iff_card ..).2
    apply le_trans (Finset.card_le_card (show observed geo ⊆ historyCodes L from ?_)) (hG M K L hm hl)
    intro g hg
    obtain ⟨a,rfl⟩ := (mem_observed ..).1 hg
    exact historyCode_mem (w a)
  have hzero : Codes (hist 0) (B^(C*M^4)) := by
    change Codes (fullHist geo w x (boundary L (M^2) 0)) _
    rw [boundary_zero]
    exact initialHistory geo w x (pre.mono (up (by dsimp [C];omega)))
  apply (codes_iff_card ..).2
  apply observed_blocks_le (Y:=fun j => I → Fin (span L (M^2) j) → Fin 2 → Option GateSign)
    hist _ M (M^2) B C hm (le_refl _) bp hzero
  · intro j _ y
    let s := d j
    let k := span L (M^2) j
    have sk : s+k = d (j+1) := boundary_step ..
    have hkl : s+k≤L := sk ▸ boundary_le ..
    have hks : k≤M^2 := span_le ..
    have hk' : max 1 k ≤ M^2 := max_le (Nat.one_le_pow _ _ hm) hks
    let first (a : {a // hist j a = y}) := firstWord x s k (w a.val)
    refine ⟨first,?_,?_⟩
    · apply Codes.mono (rst I A _ K k L s pid inj hk hkl geo w x y)
      exact (firstReset_and_cuts_budget R 4 M K L (max 1 k) hR hk hm hl hk').1.trans
        (up (by dsimp [C,CR]; omega))
    · intro z
      have hwin := window_after_reset geo w x pid inj F s k hkl y z
        (fun r hr => lay s r (by omega))
      have ch := (firstReset_and_cuts_budget R 4 M K L k hR hk hm hl hks).2.trans
        (up (by dsimp [C];omega))
      have h := hwin.mono ch
      change Codes (fun a : {b : {a // fullHist geo w x s a = y} // firstWord x s k (w b.val) = z} => fullHist geo w x (d (j+1)) a.val.val) _
      rw [← sk]
      exact h
  · dsimp only [hist,d]
    rw [last_boundary hl]
    intro y
    exact (read I A _ L geo w x thresh y).mono ((readoutBudget T M K L hT hm hk hl pid inj).trans
      (up (by dsimp [C,CT];omega)))

#print axioms geometric_entropy
end CWL.Geometry
