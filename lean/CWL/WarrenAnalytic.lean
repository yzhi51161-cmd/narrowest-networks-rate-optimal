import CWL.CapacityBase
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

noncomputable section
open MvPolynomial Set Filter
open scoped BigOperators Topology
namespace CWL

/-- A single quadratic ball factor keeps every positive maximum inside the compact box. -/
def warrenBarrier {P I : Type} [Fintype P] [Fintype I]
    (q : I → MvPolynomial P ℝ) (R : ℝ) : MvPolynomial P ℝ :=
  (∏ i, q i)^2 * (C (R^2) - ∑ j : P, (X j)^2)

private theorem partial_line {P : Type} [DecidableEq P] (p : MvPolynomial P ℝ)
    (x : P → ℝ) (i : P) :
    HasDerivAt (fun t : ℝ => eval (Function.update x i t) p)
      (eval x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using (hasDerivAt_const (x i) a)
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | mul_X f j hf =>
    by_cases h : j = i
    · subst j
      simpa [pderiv_mul, Function.update_eq_self, add_comm, mul_comm] using
        hf.mul (hasDerivAt_id (x i))
    · simpa [pderiv_mul, h, Function.update_of_ne, Function.update_eq_self, mul_comm] using
        hf.mul (hasDerivAt_const (x i) (x j))

private theorem partial_zero {P : Type} (p : MvPolynomial P ℝ) (x : P → ℝ)
    (h : IsLocalMax (fun u => eval u p) x) (i : P) :
    eval x (pderiv i p) = 0 := by
  classical
  have hc : Continuous (fun t : ℝ => Function.update x i t) :=
    continuous_const.update i continuous_id
  have h' : IsLocalMax (fun u => eval u p) (Function.update x i (x i)) := by simpa using h
  exact (partial_line p x i).deriv.symm.trans (h'.comp_continuous hc.continuousAt).deriv_eq_zero

private theorem common_pos_le {S : Type} [Fintype S] (f : S → ℝ) (h : ∀ s, 0 < f s) :
    ∃ a : ℝ, 0 < a ∧ ∀ s, a ≤ f s := by
  classical
  let t : Finset ℝ := insert 1 (Finset.univ.image f)
  have ht : t.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  refine ⟨t.min' ht, ?_, fun s => t.min'_le _ (Finset.mem_insert_of_mem (by simp))⟩
  have hm := t.min'_mem ht
  rcases Finset.mem_insert.mp hm with hm | hm
  · rw [hm]; norm_num
  · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
    rw [← hs]; exact h s

/-- A simultaneous perturbation produces one distinct stationary point per strict pattern.
No nondegeneracy or multivariate Bézout is assumed. -/
theorem warren_critical {P I S : Type} [Fintype P] [Fintype I] [Fintype S]
    (q : I → MvPolynomial P ℝ) (w : S → P → ℝ)
    (hnz : ∀ s i, eval (w s) (q i) ≠ 0)
    (hinj : Function.Injective (fun s => signs q (w s))) (e : ℕ) :
    ∃ (R δ : ℝ) (z : S → P → ℝ), 0 < δ ∧ Function.Injective z ∧
      ∀ s i, eval (z s) (pderiv i (warrenBarrier q R -
          C δ * ∑ j : P, (X j)^(2*e))) = 0 := by
  classical
  let sq : (P → ℝ) → ℝ := fun x => ∑ i, (x i)^2
  let pen : (P → ℝ) → ℝ := fun x => ∑ i, (x i)^(2*e)
  have sq0 (x) : 0 ≤ sq x := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have pen0 (x) : 0 ≤ pen x := Finset.sum_nonneg (fun j _ => (even_two_mul e).pow_nonneg _)
  let R : ℝ := 1 + ∑ s, sq (w s)
  have R1 : 1 ≤ R := by dsimp [R]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => sq0 _)
  have R0 : 0 < R := by linarith
  have hw (s) : sq (w s) < R^2 := by
    have h : sq (w s) ≤ ∑ t, sq (w t) :=
      Finset.single_le_sum (fun t _ => sq0 _) (Finset.mem_univ s)
    have hsum : sq (w s) < R := by dsimp [R]; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr R1) R0.le]
  let B := warrenBarrier q R
  have evB (x : P → ℝ) : eval x B = (∏ i, eval x (q i))^2 * (R^2 - sq x) := by
    simp [B,warrenBarrier,sq]
  have Bw (s) : 0 < eval (w s) B := by
    rw [evB]
    exact mul_pos (sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hnz s i)) (sub_pos.mpr (hw s))
  obtain ⟨δ,hδ,hsml⟩ := common_pos_le (fun s => eval (w s) B / (1+pen (w s)))
    (fun s => div_pos (Bw s) (by linarith [pen0 (w s)]))
  let H : MvPolynomial P ℝ := B - C δ * ∑ j : P, (X j)^(2*e)
  have evH (x : P → ℝ) : eval x H = eval x B - δ * pen x := by simp [H,pen]
  have Hpos (s) : 0 < eval (w s) H := by
    have h := (le_div_iff₀ (show 0 < 1 + pen (w s) by linarith [pen0 (w s)])).mp (hsml s)
    rw [evH]; linarith [h]
  have inside (x : P → ℝ) (hx : sq x < R^2) (i : P) : -R < x i ∧ x i < R := by
    have h : (x i)^2 ≤ sq x := Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_lt.mp ((sq_lt_sq.mp (h.trans_lt hx)).trans_eq (abs_of_pos R0))
  let T : Set (P → ℝ) := Icc (fun _ => -R) (fun _ => R)
  have hcompact : IsCompact T := isCompact_Icc
  have points (s : S) : ∃ x : P → ℝ, signs q x = signs q (w s) ∧
      IsLocalMax (fun u => eval u H) x := by
    let U : Set (P → ℝ) := ⋂ i, {x | 0 ≤ eval (w s) (q i) * eval x (q i)}
    have Uclosed : IsClosed U := isClosed_iInter (fun i => isClosed_le continuous_const
      (continuous_const.mul (q i).continuous_eval))
    have wsT : w s ∈ T :=
      ⟨fun i => (inside _ (hw s) i).1.le, fun i => (inside _ (hw s) i).2.le⟩
    have wsU : w s ∈ U := by
      simp only [U, mem_iInter, mem_setOf_eq]
      exact fun i => mul_self_nonneg _
    obtain ⟨x,hx,hmax⟩ := (hcompact.inter_right Uclosed).exists_isMaxOn
      ⟨w s,wsT,wsU⟩ H.continuous_eval.continuousOn
    have hxH : 0 < eval x H := (Hpos s).trans_le (isMaxOn_iff.mp hmax _ ⟨wsT,wsU⟩)
    have hxB : 0 < eval x B := by rw [evH] at hxH; linarith [mul_nonneg hδ.le (pen0 x)]
    rw [evB] at hxB
    have hxball : sq x < R^2 := by
      exact sub_pos.mp (pos_of_mul_pos_right hxB (sq_nonneg _))
    have hxprod : (∏ i, eval x (q i)) ≠ 0 := by
      intro hz; rw [hz] at hxB; simp at hxB
    have hnz' : ∀ i, eval x (q i) ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp hxprod i (Finset.mem_univ _)
    have hxstrict (i) : 0 < eval (w s) (q i) * eval x (q i) :=
      lt_of_le_of_ne (mem_iInter.mp hx.2 i) (Ne.symm (mul_ne_zero (hnz s i) (hnz' i)))
    refine ⟨x,?_,hmax.isLocalMax ?_⟩
    · funext i
      rcases mul_pos_iff.mp (hxstrict i) with h | h
      · simp [signs,bit,h.1.le,h.2.le]
      · simp [signs,bit,not_le.mpr h.1,not_le.mpr h.2]
    · have hbox : ∀ᶠ y : P → ℝ in 𝓝 x, ∀ i, -R < y i ∧ y i < R :=
        eventually_all.mpr fun i => by
          have hi : Tendsto (fun y : P → ℝ => y i) (𝓝 x) (𝓝 (x i)) := (continuous_apply i).continuousAt
          exact (hi.eventually_const_lt (inside _ hxball i).1).and (hi.eventually_lt_const (inside _ hxball i).2)
      have hreg : ∀ᶠ y : P → ℝ in 𝓝 x, ∀ i, 0 < eval (w s) (q i) * eval y (q i) :=
        eventually_all.mpr fun i => by
          have hi : Tendsto (fun y : P → ℝ => eval (w s) (q i) * eval y (q i)) (𝓝 x)
              (𝓝 (eval (w s) (q i) * eval x (q i))) := (continuous_const.mul (q i).continuous_eval).continuousAt
          exact hi.eventually_const_lt (hxstrict i)
      filter_upwards [hbox,hreg] with y hy hsign
      exact ⟨⟨fun i => (hy i).1.le, fun i => (hy i).2.le⟩,mem_iInter.mpr fun i => (hsign i).le⟩
  choose z hz hmax using points
  refine ⟨R,δ,z,hδ,?_,fun s i => partial_zero H _ (hmax s) i⟩
  intro s t he
  apply hinj
  change signs q (w s) = signs q (w t)
  rw [← hz s, ← hz t, he]

end CWL
