import CWL.FirstReset
import CWL.OrderedSigns

noncomputable section
namespace CWL.Geometry
open Classical in
attribute [local instance] propDecidable

/-- Convert the polynomial counter's two weak signs into the ordered-cut alphabet. -/
def GateSign.fromWeak (b : Bool × Bool) : GateSign :=
  if b.1 then (if b.2 then .zero else .pos) else .neg

def GateSign.toWeak : GateSign → Bool × Bool
  | .neg => (false,true)
  | .zero => (true,true)
  | .pos => (true,false)

@[simp] theorem GateSign.fromWeak_toWeak (s : GateSign) : fromWeak (toWeak s) = s := by
  cases s <;> rfl

theorem GateSign.toWeak_real (x : ℝ) : (gateSign x).toWeak = CWL.gatePair x := by
  rcases lt_trichotomy x 0 with hn | he | hp
  · simp [gateSign, hn, GateSign.toWeak, CWL.gatePair, CWL.bit, not_le.mpr hn, hn.le]
  · subst x; norm_num [gateSign, GateSign.toWeak, CWL.gatePair, CWL.bit]
  · simp [gateSign, not_lt.mpr hp.le, ne_of_gt hp, GateSign.toWeak, CWL.gatePair, CWL.bit,
      hp.le, not_le.mpr hp]

@[simp] theorem GateSign.fromWeak_real (x : ℝ) : fromWeak (CWL.gatePair x) = gateSign x := by
  rw [← toWeak_real, fromWeak_toWeak]

abbrev GeometryPrefix (K k : ℕ) := Fin K → Fin k → Fin 2 → Option GateSign

def asGeometryPrefix {K k} (m : CWL.ResetWord K k) : GeometryPrefix K k :=
  fun i r j => (m i r j).map GateSign.fromWeak

/-- The rank-cut and first-reset counters really see the same trits, including equality. -/
theorem geometryPrefix_real {K k L} (w : CWL.Coord 2 L → ℝ) (z : Fin K → Fin 2 → CWL.Poly 2 L)
    (s : ℕ) (i : Fin K) (r : Fin k) (j : Fin 2) :
    asGeometryPrefix (CWL.realResetWord w z s) i r j =
    (if _ : CWL.beforeReset (CWL.blockGate w s (z i)) r.val
     then some (gateSign (CWL.blockGate w s (z i) r.val j)) else none) := by
  classical
  by_cases h : CWL.beforeReset (CWL.blockGate w s (z i)) r.val <;>
    simp [asGeometryPrefix, CWL.realResetWord, h]

theorem geometry_first_reset_count (hw : CWL.WarrenBound) : ∃ C : ℕ, 0 < C ∧
    ∀ K k L s : ℕ, 0 < K → 0 < k → s+k ≤ L →
    ∀ z : Fin K → Fin 2 → CWL.Poly 2 L, (∀ i j, (z i j).totalDegree ≤ s) →
      ((CWL.realResetSet (k:=k) z s).image asGeometryPrefix).card ≤
        (C*(K*(k*(2*2)))*(L+1))^(C*((L+1)*(2*3))) := by
  classical
  obtain ⟨C,hC,hh⟩ := CWL.block_first_reset_count hw
  refine ⟨C,hC,?_⟩
  intro K k L s hK hk hl z hz
  exact Finset.card_image_le.trans (hh K k L s hK hk hl z hz)

#print axioms geometry_first_reset_count
end CWL.Geometry
