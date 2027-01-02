import CWL.PhysicalPacking

/-! A conditional consolidation of the remaining two *geometric* obligations.
It is intentionally not declared as the unconditional width-two theorem. -/
noncomputable section
namespace CWL.Geometry
open CWL

theorem blockCount_mono {G : BPack.GoodPred} {a b : ℕ} (h : a≤b)
    (f : BPack.BlockCount G a) : BPack.BlockCount G b := by
  intro M L K ε x s hL hM hK he hx ho
  exact (f M L K ε x s hL hM hK he hx ho).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ h))

theorem badIntervals_mono {G : BPack.GoodPred} {a b : ℕ} (h : a≤b)
    (f : BPack.BadIntervals G a) : BPack.BadIntervals G b := by
  intro L ε n hL he hε hw hd hshort
  obtain ⟨J,u,v,hJ,huv,hLen,hgood⟩ := f L ε n hL he hε hw hd hshort
  refine ⟨J,u,v,hJ.trans (Nat.mul_le_mul_right _ h),huv,hLen.trans ?_,hgood⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) he.le

theorem lower_from_physical (hw : WarrenBound) (G : ParamGood)
    (bi : ∃ c, BPack.BadIntervals (pullGood G) c) (cert : PhysicalGeometry G) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ f : ℝ → ℝ, CW4.UnitC2 f ∧ ∀ n : CW4.Net 0 1 1,
        CW4.BoundWidth 2 n → n.depth ≤ L →
          ∃ x ∈ CW4.seg, c/(L:ℝ)^((7:ℝ)/2) ≤ |BPack.scalar n x-f x| := by
  obtain ⟨p,hp⟩ := bi
  obtain ⟨q,hq⟩ := blockCount_of_physical hw G cert
  exact BPack.lower_from_geometry (pullGood G) (max p q)
    (badIntervals_mono (le_max_left ..) hp) (blockCount_mono (le_max_right ..) hq)

#print axioms lower_from_physical
end CWL.Geometry
