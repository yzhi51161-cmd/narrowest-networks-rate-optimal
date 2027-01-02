import CW4.Pad

noncomputable section
namespace CW4
open Set Metric

private theorem pad_same (m : ℕ) (x : V m) :
    zeroPadLin m m x = x := by
  funext j
  simp [zeroPadLin]

/-- Perturb every linear part by minus a common small multiple of the
identity (or the rectangular coordinate projection/embedding). -/
def Net.perturbEval {α : ℝ} {i o : ℕ} (n : Net α i o) (e : ℝ) (x : V i) : V o :=
  match n with
  | .out A => A x - e • zeroPadLin _ _ x
  | .layer A t => t.perturbEval e (act α (A x - e • zeroPadLin _ _ x))

@[simp] theorem Net.perturbEval_zero {α : ℝ} {i o : ℕ} (n : Net α i o) (x : V i) :
    n.perturbEval 0 x = n.eval x := by
  induction n with
  | out A => simp [Net.perturbEval, Net.eval]
  | layer A t ih => simp [Net.perturbEval, Net.eval, ih]

theorem Net.continuous_perturbEval {α : ℝ} {i o : ℕ} (n : Net α i o) :
    Continuous (fun p : ℝ × V i => n.perturbEval p.1 p.2) := by
  induction n with
  | out A =>
    exact (A.continuous_of_finiteDimensional.comp continuous_snd).sub
      (continuous_fst.smul ((zeroPadLin _ _).continuous_of_finiteDimensional.comp continuous_snd))
  | @layer i h o A t ih =>
    let B : ℝ × V i → V h := fun p => A p.2 - p.1 • zeroPadLin i h p.2
    have hB : Continuous B :=
      (A.continuous_of_finiteDimensional.comp continuous_snd).sub
      (continuous_fst.smul ((zeroPadLin i h).continuous_of_finiteDimensional.comp continuous_snd))
    have ha : Continuous (fun p => act α (B p)) := by
      apply continuous_pi
      intro j
      have hj := (continuous_apply j).comp hB
      exact hj.max (continuous_const.mul hj)
    exact ih.comp (continuous_fst.prodMk ha)

private theorem rho_strictMono {α : ℝ} (hα : 0 < α) :
    StrictMono (rho α) := by
  intro x y hxy
  unfold rho
  rcases le_total x (α*x) with h | h
  · rw [max_eq_right h]
    exact (mul_lt_mul_of_pos_left hxy hα).trans_le (le_max_right _ _)
  · rw [max_eq_left h]
    exact hxy.trans_le (le_max_left _ _)

private theorem act_injective {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Function.Injective (act α (n := m)) := by
  intro x y h
  funext j
  exact (rho_strictMono hα).injective (congrFun h j)

private theorem affine_perturb_inj {m : ℕ} (A : Aff m m) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ e ∉ S, Function.Injective (fun x => A x - e • zeroPadLin m m x) := by
  let p := A.linear.charpoly
  refine ⟨{e | p.IsRoot e}, Polynomial.finite_setOf_isRoot A.linear.charpoly_monic.ne_zero, ?_⟩
  intro e he
  have hd : (algebraMap ℝ (Module.End ℝ (V m)) e - A.linear).det ≠ 0 := by
    rw [← A.linear.eval_charpoly]
    exact he
  have hi : Function.Injective (algebraMap ℝ (Module.End ℝ (V m)) e - A.linear) := by
    rw [← LinearMap.ker_eq_bot, ← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot]
    exact hd
  intro x y hxy
  apply hi
  simp only [pad_same] at hxy
  have hx : A x = A.linear x + A 0 := congrFun A.decomp x
  have hy : A y = A.linear y + A 0 := congrFun A.decomp y
  rw [hx, hy] at hxy
  change e • x - A.linear x = e • y - A.linear y
  calc
    e • x - A.linear x = A 0 - (A.linear x + A 0 - e • x) := by abel
    _ = A 0 - (A.linear y + A 0 - e • y) := by rw [hxy]
    _ = e • y - A.linear y := by abel

/-- A finite exceptional set works simultaneously for all layers.
The equality premises permit induction through the dependent network type. -/
theorem Net.perturbEval_inj {α : ℝ} {i o : ℕ} (n : Net α i o)
    (hi : i = 2) (ho : o = 2) (hn : ExactWidth 2 n) (hα : 0 < α) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ e ∉ S, Function.Injective (n.perturbEval e) := by
  induction n with
  | @out i' o' A =>
    subst i'; subst o'
    simpa [Net.perturbEval] using affine_perturb_inj A
  | @layer i h o A t ih =>
    have hh : h = 2 := hn h (by simp [Net.widths])
    have ht : ExactWidth 2 t := fun d hd => hn d (by simp [Net.widths, hd])
    subst i; subst h; subst o
    obtain ⟨S, hS, hSi⟩ := affine_perturb_inj A
    obtain ⟨T, hT, hTi⟩ := ih rfl rfl ht
    refine ⟨S ∪ T, hS.union hT, fun e he => ?_⟩
    have hSe : e ∉ S := fun h => he (Or.inl h)
    have hTe : e ∉ T := fun h => he (Or.inr h)
    exact (hTi e hTe).comp ((act_injective hα 2).comp (hSi e hSe))

/-- Embed the scalar domain in the plane, then perturb the padded square
network. This applies even to affine output-only and width-zero layers. -/
theorem Net.approx_injective_curve {α : ℝ} (hα : 0 < α) (n : Net α 1 2)
    (hn : BoundWidth 2 n) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ → V 2, Continuous g ∧ Function.Injective g ∧
      ∀ t ∈ seg, ∀ j, |g t j - n.eval (vec1 t) j| < ε := by
  obtain ⟨q,hq,_,he⟩ := n.pad_hidden hn
  let P : Aff 2 1 := (LinearMap.pi fun _ : Fin 1 => LinearMap.proj (0 : Fin 2)).toAffineMap
  let E : ℝ → V 2 := fun t => vec2 t 0
  have hE : Continuous E := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_id
    · exact continuous_const
  have hEinj : Function.Injective E := fun x y h => congrFun h 0
  have hPE (t : ℝ) : P (E t) = vec1 t := by ext j; rfl
  let w := q.pre P
  have hw : ExactWidth 2 w := by simpa [w, ExactWidth] using hq
  obtain ⟨S,hS,hI⟩ := w.perturbEval_inj rfl rfl hw hα
  let H : ℝ × ℝ → V 2 := fun p => w.perturbEval p.1 (E p.2)
  have hH : Continuous H := w.continuous_perturbEval.comp
    (continuous_fst.prodMk (hE.comp continuous_snd))
  let K := Icc (0:ℝ) 1 ×ˢ seg
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hH.continuousOn) ε hε
  have hpos : 0 < min δ 1 := lt_min hδ zero_lt_one
  obtain ⟨e, heI, heS⟩ := ((Ioo_infinite hpos).diff hS).nonempty
  refine ⟨fun t => H (e,t), hH.comp (continuous_const.prodMk continuous_id),
    (hI e heS).comp hEinj, ?_⟩
  intro t ht j
  have he0 : 0 < e := heI.1
  have he1 : e ≤ 1 := heI.2.le.trans (min_le_right _ _)
  have hed : e < δ := heI.2.trans_le (min_le_left _ _)
  have hD : dist (e,t) (0,t) < δ := by
    simp [Prod.dist_eq, abs_of_pos he0, hed, hδ]
  have hh := hU (e,t) ⟨⟨he0.le,he1⟩,ht⟩ (0,t) ⟨by simp,ht⟩ hD
  have hj := (dist_pi_lt_iff hε).mp hh j
  rw [Real.dist_eq] at hj
  simpa [H, w, hPE, he] using hj

#print axioms CW4.Net.approx_injective_curve
end CW4
