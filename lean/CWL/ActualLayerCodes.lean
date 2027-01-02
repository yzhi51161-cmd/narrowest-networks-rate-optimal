import CWL.MaskTransport
import CWL.CarrierGates

noncomputable section
namespace CWL.Geometry
open CWL

def actualGateMask {L} (w : Coord 2 L → ℝ) (y : Vec 2) (d : ℕ) (j : Fin 2) :=
  gateSign (affineStep (weights w d) (run 0 (weights w) y d) j)

def realizedPos {L} (w : Coord 2 L → ℝ) (y : Vec 2) (s r : ℕ) (b : Fin r × Fin 2) :=
  run 0 (weights w) y (s+r) (pivot (blockWire w s r b))

/-- The original network row, not a surrogate ordered function: the only
conditions left to the geometry are (i) the two coordinate order facts on
the picked edges, (ii) deterministic transport for old-mask cells. Labels
are the actual last-reset labels. For the other samples, the conditioned
first-reset table supplies the new mask and edge. -/
theorem actual_layer_codes {A I E : Type} [Fintype I] {K L : ℕ}
    (pid : I → Fin K) (hi : Function.Injective pid)
    (w : A → Coord 2 L → ℝ) (y : I → Vec 2) (s r : ℕ)
    (old : I → Prop) [DecidablePred old]
    (lab : {i // old i} → Fin r × Fin 2)
    (hl : ∀ a (i : {i // old i}), recentLabel (realBlockMask (w a) (y i.val) s) r = some (lab i))
    (rank : {i // old i} → ℕ) (face : (Fin r × Fin 2) → ℕ → Bool)
    (diff : ∀ a i j, lab i = lab j → rank i < rank j →
      realizedPos (w a) (y i.val) s r (lab i) < realizedPos (w a) (y j.val) s r (lab j))
    (same : ∀ a i j, lab i = lab j → rank i = rank j → pid i.val < pid j.val →
      if face (lab i) (rank i) then
        realizedPos (w a) (y i.val) s r (lab i) < realizedPos (w a) (y j.val) s r (lab j)
      else realizedPos (w a) (y j.val) s r (lab j) < realizedPos (w a) (y i.val) s r (lab i))
    (firstMask : I → Mask2) (firstEdge : I → Option E)
    (oldEdge : {i // old i} → E) (lookup : E → Mask2 → Option E)
    (target : A → I → Option E)
    (hnew : ∀ a i, ¬ old i → actualGateMask (w a) (y i) (s+r) = firstMask i ∧ target a i = firstEdge i)
    (howner : ∀ a (i : {i // old i}), target a i.val =
      lookup (oldEdge i) (actualGateMask (w a) (y i.val) (s+r))) :
    Codes (fun a => (fun i => actualGateMask (w a) (y i) (s+r),target a))
      ((4*(K+1))^(2*(r*2))) := by
  classical
  let e : Fin r × Fin 2 ≃ Fin (r*2) := finProdFinEquiv
  let sl (a : A) (l : Fin (r*2)) := gateSlope (weights (w a) (s+r)) (blockWire (w a) s r (e.symm l))
  let bs (a : A) (l : Fin (r*2)) := gateBias (weights (w a) (s+r)) (blockWire (w a) s r (e.symm l))
  apply codes_replayed_layer pid hi old (fun i => e (lab i)) rank (fun l => face (e.symm l))
      (fun a i => realizedPos (w a) (y i.val) s r (lab i)) ?_ ?_ sl bs firstMask firstEdge
      oldEdge lookup _ target ?_ hnew howner
  · intro a i j l h; exact diff a i j (e.injective l) h
  · intro a i j l h o; simpa using same a i j (e.injective l) h o
  · intro a i j
    apply congrArg gateSign
    simpa only [sl,bs,Equiv.symm_apply_apply] using true_gate_formula (w a) (y i.val) s r (lab i) (hl a i) j

def blockHistory {A I E : Type} (mask : A → ℕ → I → Mask2)
    (edge : A → ℕ → I → Option E) (r : ℕ) (a : A) :
    (Fin r → I → Mask2) × (I → Option E) := (fun t => mask a t.val,edge a r)

theorem next_hist_from_pair {A I E : Type} (mask : A → ℕ → I → Mask2)
    (edge : A → ℕ → I → Option E) (r m : ℕ) (y : (Fin r→I→Mask2) × (I→Option E))
    (hp : Codes (fun a : {a : A // blockHistory mask edge r a = y} =>
        (mask a.val r,edge a.val (r+1))) m) :
    Codes (fun a : {a : A // blockHistory mask edge r a = y} => blockHistory mask edge (r+1) a.val) m := by
  apply hp.determines
  intro a b h
  have old := congrArg Prod.fst (a.property.trans b.property.symm)
  apply Prod.ext
  · funext t i
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ t.isLt) with lt|eq
    · exact congrFun (congrFun old ⟨t.val,lt⟩) i
    · simp only [blockHistory,eq]
      exact congrFun (congrArg Prod.fst h) i
  · exact congrArg (fun p : (I→Mask2) × (I→Option E) => p.2) h

end CWL.Geometry
