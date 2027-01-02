import CW2.PeriodicCombCore
import CW2.ApproxBridge
import CW4.Periodic

noncomputable section
namespace CW2

private theorem tooth_lipschitz {r : ℝ} (hr : 0 < r) (c p q : ℝ) :
    |tooth c r p-tooth c r q| ≤ |p-q|/r := by
  unfold tooth
  have hh : |max (1-|p-c|/r) 0-max (1-|q-c|/r) 0| ≤ 
      |(1-|p-c|/r)-(1-|q-c|/r)| := by
    rcases le_total (1-|p-c|/r) 0 with h1|h1 <;>
      rcases le_total (1-|q-c|/r) 0 with h2|h2 <;>
      simp only [max_eq_right,max_eq_left,h1,h2] <;> rw [abs_le] <;>
      constructor <;> linarith [le_abs_self ((1-|p-c|/r)-(1-|q-c|/r)),
        neg_le_abs ((1-|p-c|/r)-(1-|q-c|/r))]
  rw [show (1-|p-c|/r)-(1-|q-c|/r)=(|q-c|-|p-c|)/r by ring,
    abs_div,abs_of_pos hr,abs_sub_comm |q-c| |p-c|] at hh
  have h' := abs_abs_sub_abs_le_abs_sub (p-c) (q-c)
  rw [show (p-c)-(q-c)=p-q by ring] at h'
  exact hh.trans (div_le_div_of_nonneg_right h' hr.le)

theorem approxCompiles_altTeeth_fast {α a off r : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ha : 0 < a) (hr : 0 < r) (ho : r ≤ off) (ho' : off+r ≤ 4*a) (k : ℕ) :
    ApproxCompiles α (2*k+6) (shearX (altTeeth a off r (2^k)).run) := by
  have hC : Continuous (shearY (tooth off r)) := by unfold shearY tooth; fun_prop
  have h0 : Compiles α 6 (shearY (tooth off r)) := by
    convert compiles_shearY hα hα' (toothSpline off r) using 1
    funext z; simp [shearY,toothSpline_run hr]
  have hg0 : CW4.GlobalApprox α 2 6 (CW4.planeShear (tooth off r)) :=
    approxCompiles_of_compiles h0 hC
  let g := fun u => tooth off r (4*a*u)
  have hg : CW4.GlobalApprox α 2 6 (CW4.planeShear g) := by
    have H := CW4.sand2 hg0 (CW4.aff2 (4*a) 0 0 0 1 0) (CW4.aff2 (1/(4*a)) 0 0 0 1 0)
    convert H using 1
    funext z; funext i; fin_cases i <;> simp [g] <;> field_simp <;> ring
  have hbound : ∀ u, |g u| ≤ 1 := fun u => by
    obtain ⟨h1,h2⟩ := tooth_bounds hr off (4*a*u)
    exact (abs_of_nonneg h1).trans_le h2
  have hlip : ∀ x y, |g x-g y| ≤ (4*a/r)*|x-y| := by
    intro x y
    have h := tooth_lipschitz hr off (4*a*x) (4*a*y)
    rw [show 4*a*x-4*a*y=4*a*(x-y) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*a)] at h
    convert h using 1 <;> ring
  have hzero : g 0=0 := by dsimp [g]; apply tooth_left hr; linarith
  have hone : g 1=0 := by dsimp [g]; apply tooth_right hr; linarith
  have hfold := CW4.ga_foldN hα hα' hg (by positivity : 0 ≤ 4*a/r) zero_le_one hbound hlip hzero hone k
  let L := edge a (2^k)
  have hL : 0 < L := by dsimp [L,edge]; positivity
  have hFinal := CW4.sand2 hfold (CW4.aff2 (1/L) 0 0 0 1 0) (CW4.aff2 L 0 0 0 1 0)
  apply approxCompiles_of_globalX
  rw [show 2*k+6=6+2*k by omega]
  convert hFinal using 1
  funext z; funext i; fin_cases i
  · simp <;> field_simp <;> ring
  · simp [g,L,div_eq_inv_mul]
    simpa [div_eq_inv_mul] using (foldN_altTeeth ha hr ho ho' k (z 0)).symm

theorem approxCompiles_altTeeth {α a off r : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ha : 0 < a) (hr : 0 < r) (ho : r ≤ off) (ho' : off+r ≤ 4*a) (k : ℕ) :
    ApproxCompiles α (min (6*2^k) (2*k+6)) (shearX (altTeeth a off r (2^k)).run) := by
  by_cases h : 6*2^k ≤ 2*k+6
  · rw [min_eq_left h]
    apply approxCompiles_of_compiles
    · convert compiles_shearX hα hα' (altTeeth a off r (2^k)) using 1 <;> simp <;> omega
    · unfold shearX; fun_prop
  · rw [min_eq_right (le_of_not_ge h)]
    exact approxCompiles_altTeeth_fast hα hα' ha hr ho ho' k

/-- Scaling a signed comb amplitude uses only affine input/output rescalings. -/
theorem approxCompiles_altTeeth_scale {α a off r : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ha : 0 < a) (hr : 0 < r) (ho : r ≤ off) (ho' : off+r ≤ 4*a) (k : ℕ) (amp : ℝ) :
    ApproxCompiles α (min (6*2^k) (2*k+6)) (shearX ((altTeeth a off r (2^k)).scale amp).run) := by
  let D := min (6*2^k) (2*k+6)
  by_cases h : amp=0
  · subst amp
    have he : shearX ((altTeeth a off r (2^k)).scale 0).run=Affine.ident.run := by
      funext z; simp [shearX]
    rw [he]
    exact approxCompiles_mono (approxCompiles_of_compiles (compiles_affine α Affine.ident) Affine.ident.continuous_run) (Nat.zero_le _)
  · let A : Affine := ⟨1/amp,0,0,1,0,0⟩
    let B : Affine := ⟨amp,0,0,1,0,0⟩
    have hA := approxCompiles_of_compiles (compiles_affine α A) A.continuous_run
    have hB := approxCompiles_of_compiles (compiles_affine α B) B.continuous_run
    have hh := approxCompiles_seq (approxCompiles_seq hA (approxCompiles_altTeeth hα hα' ha hr ho ho' k)) hB
    convert hh using 1
    · simp [D]
    · funext z; apply Prod.ext <;> simp [A,B,Affine.run,shearX] <;> field_simp <;> ring

end CW2
