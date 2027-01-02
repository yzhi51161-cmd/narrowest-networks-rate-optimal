import CW2.GroupAssembly
import CW2.CoarseMatched

noncomputable section
namespace CW2.Grouped
open CW2.CodeSwitch

def matchedMap {α : ℝ} (R R' : Reversible α) (G : HingeSum) (T : ℕ→ℝ→ℝ)
    (ps : ℕ→GroupSpec) (base : HingeSum) (ε D : ℝ) : Point→Point :=
  (scaleOut D ε).run ∘ (shearY (G.scale ε).run ∘
    (R'.I ∘ (groupedScanner T ps base ε ∘ (R.F ∘ (scaleIn D ε).run))))

theorem matchedMap_output {α D ε : ℝ} (hD : D≠0) (hε : ε≠0)
    (R R' : Reversible α) (G : HingeSum) (T : ℕ→ℝ→ℝ) (ps : ℕ→GroupSpec)
    (base : HingeSum) (x y : ℝ) (z : Point)
    (hh : R'.I (groupedScanner T ps base ε (R.F (D*x,ε*y)))=z) :
    matchedMap R R' G T ps base ε D (x,y)=(z.1/D,z.2/ε+G.run z.1) := by
  simp only [matchedMap,Function.comp_apply,scaleIn,Affine.run,zero_mul,add_zero,zero_add,
    hh,shearY,HingeSum.run_scale,scaleOut]
  apply Prod.ext <;> dsimp <;> field_simp [hD,hε] <;> ring

theorem matchedMap_compiles {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (R R' : Reversible α) (G : HingeSum) (T : ℕ→ℝ→ℝ) (ps : ℕ→GroupSpec)
    (base : HingeSum) (ε D : ℝ) (m : ℕ)
    (hTc : ∀ g,Continuous (T g) ∧ Compiles α (2*m) (liftQ (T g)))
    (hraw : ∀ g <7, ApproxCompiles α (ps g).cost ((ps g).raw ε)) :
    ApproxCompiles α (R.cost+R'.cost+2*G.knots.length+costSum ps 7+14*m+2*base.knots.length)
      (matchedMap R R' G T ps base ε D) := by
  have hi := approxCompiles_of_compiles (compiles_affine α (scaleIn D ε)) (Affine.continuous_run _)
  have hf := approxCompiles_of_compiles R.compF R.contF
  have hs := groupedScanner_compiles ha hb T ps base ε m hTc hraw
  have hu := approxCompiles_of_compiles R'.compI R'.contI
  have hg := approxCompiles_of_compiles (compiles_shearY ha hb (G.scale ε)) (by unfold shearY; fun_prop)
  have ho := approxCompiles_of_compiles (compiles_affine α (scaleOut D ε)) (Affine.continuous_run _)
  have h := approxCompiles_seq (approxCompiles_seq (approxCompiles_seq (approxCompiles_seq (approxCompiles_seq hi hf) hs) hu) hg) ho
  simp only [HingeSum.scale_length] at h
  convert h using 1 <;> first | rfl | omega

theorem matched_output_error {D ε τ X Y : ℝ} (hD : 0<D) (hε : 0<ε)
    (hε' : ε≤1) (hτ : 0<τ) (G J M : HingeSum)
    (hsplit : ∀ t, G.run t=J.run t+M.run t)
    (z : Point) (hz : dist z (X,ε*(Y+J.run X))≤ε*τ) :
    |z.1/D-X/D|+|z.2/ε+M.run z.1-(Y+G.run X)| ≤
      τ*(1+1/D+slopeBudget M) := by
  simp only [Prod.dist_eq,Real.dist_eq] at hz
  have hx : |z.1-X|≤ε*τ := (le_max_left _ _).trans hz
  have hy : |z.2-ε*(Y+J.run X)|≤ε*τ := (le_max_right _ _).trans hz
  have ht : ε*τ≤τ := by nlinarith [mul_nonneg (sub_nonneg.mpr hε') hτ.le]
  have hxd : |z.1/D-X/D|≤τ/D := by
    rw [show z.1/D-X/D=(z.1-X)/D by ring,abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right (hx.trans ht) hD.le
  have hyd : |z.2/ε-(Y+J.run X)|≤τ := by
    rw [show z.2/ε-(Y+J.run X)=(z.2-ε*(Y+J.run X))/ε by field_simp <;> ring,
      abs_div,abs_of_pos hε]
    exact (div_le_iff₀ hε).2 (by linarith [hy])
  have hL := M.lipschitz_est z.1 X
  have hL' := mul_le_mul_of_nonneg_left (hx.trans ht) (slopeBudget_nonneg M)
  rw [hsplit]
  have h0 : z.2/ε+M.run z.1-(Y+(J.run X+M.run X)) =
      (z.2/ε-(Y+J.run X))+(M.run z.1-M.run X) := by ring
  rw [h0]
  have hsum := abs_add_le (z.2/ε-(Y+J.run X)) (M.run z.1-M.run X)
  rw [show τ*(1+1/D+slopeBudget M)=τ+τ/D+slopeBudget M*τ by ring]
  linarith [hsum,hL,hL',hxd,hyd]

end CW2.Grouped
