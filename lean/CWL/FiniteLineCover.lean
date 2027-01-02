import CWL.CornerBudget

noncomputable section
open CW4
open Set
namespace CWL.Geometry

/-- If a carrier contains two distinct affine parameters of a segment,
then it also contains both extrapolated endpoints. Allows degenerate carriers. -/
theorem two_samples_commonCarrier {w : Wire 2} {a b : V 2}
    {r q s t : ℝ} (hrq : r ≠ q)
    (hs : (1-r) • a + r • b = w.atParam s)
    (ht : (1-q) • a + q • b = w.atParam t) :
    ∃ u v : ℝ, a = w.atParam u ∧ b = w.atParam v := by
  have hqr : q-r ≠ 0 := sub_ne_zero.mpr hrq.symm
  have hdiff : (q-r) • (b-a) = (t-s) • w.dir := by
    funext j
    have hs' := congrFun hs j
    have ht' := congrFun ht j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Wire.atParam, Pi.sub_apply] at hs' ht' ⊢
    linarith
  have h (x : ℝ) : (1-x) • a + x • b = w.atParam (s+(x-r)/(q-r)*(t-s)) := by
    funext j
    have hs' := congrFun hs j
    have hd := congrFun hdiff j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Wire.atParam] at hs' hd ⊢
    field_simp [hqr]
    linear_combination (q-r)*hs' + (x-r)*hd
  exact ⟨s+(0-r)/(q-r)*(t-s),s+(1-r)/(q-r)*(t-s), by simpa using h 0, by simpa using h 1⟩

/-- A real closed segment covered in its entirety by finitely many affine lines
(including point-degenerate lines) is contained in one carrier. -/
theorem finite_line_cover_segment (ws : List (Wire 2)) (a b : V 2)
    (hne : a ≠ b)
    (hcov : ∀ t ∈ Icc (0:ℝ) 1, ∃ e ∈ ws, ∃ s : ℝ, (1-t) • a + t • b = e.atParam s) :
    commonCarrier ws a b := by
  classical
  let M := ws.length
  let p : Fin (M+1) → ℝ := fun i => (i.val:ℝ)/(M+1)
  have hM : 0 < ((M:ℝ)+1) := by positivity
  have hp (i : Fin (M+1)) : p i ∈ Icc (0:ℝ) 1 := by
    constructor
    · dsimp [p]; positivity
    · dsimp [p]
      apply (div_le_iff₀ hM).mpr
      rw [one_mul]
      exact_mod_cast (show i.val ≤ M+1 from Nat.le_of_lt i.isLt)
  have hinj : Function.Injective p := by
    intro i j h
    apply Fin.ext
    have e : (i.val:ℝ) = (j.val:ℝ) := (div_left_inj' hM.ne').mp h
    exact_mod_cast e
  have h (i : Fin (M+1)) : ∃ k : Fin M, ∃ s : ℝ,
      (1-p i) • a + p i • b = (ws.get k).atParam s := by
    obtain ⟨e,he,s,hs⟩ := hcov (p i) (hp i)
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp he
    exact ⟨k,s,by simpa only [hk] using hs⟩
  choose f par hpar using h
  obtain ⟨i,j,hnij,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hq : p i ≠ p j := fun e => hnij (hinj e)
  have hs := hpar i
  have ht := hpar j
  rw [← hij] at ht
  obtain ⟨u,v,hu,hv⟩ := two_samples_commonCarrier hq hs ht
  exact ⟨ws.get (f i),List.get_mem _ _,u,v,hu,hv⟩

#print axioms finite_line_cover_segment
end CWL.Geometry
