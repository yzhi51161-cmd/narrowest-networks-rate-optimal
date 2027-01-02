import CWL.BlockCodes
import CWL.CanonicalTwo
import CWL.FirstReset

noncomputable section
open MvPolynomial
namespace CWL

/-- One final Warren test on all survivors. The affine thresholds need not
be identical; indeed the result holds for arbitrary fixed real thresholds. -/
theorem last_readout_codes (hw : WarrenBound) :
    ∃ c : ℕ, 0 < c ∧ ∀ (I A : Type) [Fintype I], ∀ (L : ℕ)
      (w : A → Coord 2 L → ℝ) (x y : I → ℝ) (B : I → Mask 2 L),
      (∀ a i k, k < L → ∀ j,
        maskAt (B i) k j = maskAt (traceMask 0 (w a) (inputTwo (x i))) k j) →
      Codes (fun a i => decide (y i ≤ scalarTwo (w a) (x i)))
        ((c * max 1 (Fintype.card I) * (L+1))^(c*(6*(L+1)))) := by
  classical
  obtain ⟨c,hc,hW⟩ := hw
  refine ⟨c,hc,fun I A _ L w x y B hB => ?_⟩
  by_cases hI : 0 < Fintype.card I
  · let q : I → Poly 2 L := fun i => probe 0 (B i) (inputTwo (x i)) L 0 - C (y i)
    have hq : ∀ i, (q i).totalDegree ≤ L+1 := by
      intro i
      exact (totalDegree_sub ..).trans (max_le (probe_degree ..) (by simp))
    have cP : Fintype.card (Coord 2 L) = 6*(L+1) := by
      simp [Coord]; ring
    have count := hW (Coord 2 L) I (by rw [cP];omega) hI (L+1) (by omega) q hq
    rw [cP] at count
    rw [max_eq_right hI]
    have eqset : observed (signs q) = signSet q := by
      ext o
      simp only [mem_observed, signSet, Finset.mem_filter,Finset.mem_univ,true_and]
    have hcodes : Codes (signs q) ((c*Fintype.card I*(L+1))^(c*(6*(L+1)))) :=
      (codes_iff_card ..).2 (by rw [eqset]; exact count)
    have read (a : A) : (signs q (w a)) = fun i => decide (y i ≤ scalarTwo (w a) (x i)) := by
      funext i
      have hp := branch_congr_prefix 0 (inputTwo (x i)) (B i) (traceMask 0 (w a) (inputTwo (x i)))
        L (hB a i)
      simp only [signs, q, map_sub,eval_C,probe,eval_polyAffine,hp]
      rw [follow_real 0 (by norm_num) _ _ _ (le_refl _)]
      simp [bit,scalarTwo,sub_nonneg]
    obtain ⟨tag,ht⟩ := hcodes.pull w
    exact ⟨tag,fun a b e => (read a).symm.trans ((ht a b e).trans (read b))⟩
  · have hempty : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
    letI := hempty
    have hm : 0 < (c * max 1 (Fintype.card I) * (L+1))^(c*(6*(L+1))) := by
      have hm' : 0 < max 1 (Fintype.card I) := by omega
      positivity
    exact ⟨fun _ => ⟨0,hm⟩,fun _ _ _ => by funext i; exact isEmptyElim i⟩

end CWL
