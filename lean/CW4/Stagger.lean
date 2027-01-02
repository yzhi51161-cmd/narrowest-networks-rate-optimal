import CW4.Basic

/-! Generic staggering on a compact parameter interval. Countable exceptions
    suffice in selecting phases; compactness then gives a strictly positive
    margin simultaneously for all parameter values. -/

noncomputable section
namespace CW4.Upper
open Set

/-- Distance from a real number to the integer lattice. -/
def gridDist (x : ℝ) : ℝ := ‖(x : AddCircle (1:ℝ))‖

theorem gridDist_cont : Continuous gridDist :=
  continuous_norm.comp (AddCircle.continuous_mk' (1:ℝ))

theorem gridDist_zero_iff (x : ℝ) : gridDist x = 0 ↔ ∃ k : ℤ, x = k := by
  unfold gridDist
  rw [norm_eq_zero, AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul, eq_comm]

theorem gridDist_bound (x : ℝ) : 0 ≤ gridDist x ∧ gridDist x ≤ 1/2 := by
  refine ⟨norm_nonneg _, ?_⟩
  simpa [gridDist] using (AddCircle.norm_le_half_period (1:ℝ) (x := (x : AddCircle (1:ℝ))) one_ne_zero)

theorem gridDist_eq_of_good {x r : ℝ} (h : ∃ n : ℤ, x = (n:ℝ)+r)
    (h₀ : 0 ≤ r) (h₁ : r ≤ 1/2) : gridDist x = r := by
  obtain ⟨n, rfl⟩ := h
  have hN : ((n : ℝ) : AddCircle (1:ℝ)) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (1:ℝ)).2 ⟨n, by simp [zsmul_eq_mul]⟩
  have hr : |r| ≤ |(1:ℝ)|/2 := by simpa [abs_of_nonneg h₀] using h₁
  rw [gridDist, AddCircle.coe_add, hN, zero_add,
    (AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 hr, abs_of_nonneg h₀]

/-- The graph of a finite spline lies in finitely many affine lines. -/
def LineCover (p : ℝ → ℝ) : Prop :=
  ∃ S : Finset (ℝ × ℝ), ∀ t ∈ seg, ∃ e ∈ S, p t = e.1*t + e.2

def Hit (p : ℝ → ℝ) (β : ℝ) : Set ℝ :=
  { t | t ∈ seg ∧ ∃ k : ℤ, p t = (k:ℝ) + β }

/-- Choose a fresh translated integer grid, avoiding any countable collection
    of old hit times. The new grid itself has at most countably many hits. -/
theorem fresh_grid (p : ℝ → ℝ) (h : LineCover p) (A : Set ℝ) (hA : A.Countable) :
    ∃ β ∈ Ioo (0:ℝ) 1, (Hit p β).Countable ∧ Disjoint A (Hit p β) := by
  classical
  obtain ⟨S, hS⟩ := h
  let E : Set ℝ := (Prod.snd '' (↑S : Set (ℝ×ℝ))) ∪ (p '' A)
  have hE : E.Countable := (S.countable_toSet.image _).union (hA.image _)
  let D := image2 (fun v : ℝ => fun k : ℤ => v-(k:ℝ)) E univ
  have hD : D.Countable := hE.image2 (countable_univ : (univ : Set ℤ).Countable) _
  have hn : ¬ Ioo (0:ℝ) 1 ⊆ D := by
    intro hsub
    have hu := Cardinal.Real.Ioo_countable_iff.mp (hD.mono hsub)
    norm_num at hu
  obtain ⟨β, hβ, hf⟩ := Set.not_subset.mp hn
  have avoid (v : ℝ) (hv : v ∈ E) (k : ℤ) (he : v = (k:ℝ)+β) : False :=
    hf ⟨v,hv,k,mem_univ _, by linarith⟩
  refine ⟨β, hβ, ?_, Set.disjoint_left.mpr ?_⟩
  · let G : ↥S × ℤ → ℝ := fun w => ((w.2:ℝ)+β-w.1.val.2)/w.1.val.1
    apply (countable_range G).mono
    intro t ht
    obtain ⟨htseg,k,hk⟩ := ht
    obtain ⟨e, he, heq⟩ := hS t htseg
    have hne : e.1 ≠ 0 := by
      intro hz
      have hval : e.2 = (k:ℝ)+β := by simpa [hz] using heq.symm.trans hk
      exact avoid _ (Or.inl ⟨e, he, rfl⟩) k hval
    refine ⟨(⟨e,he⟩,k), ?_⟩
    change ((k:ℝ)+β-e.2)/e.1 = t
    apply (div_eq_iff hne).mpr
    linarith [heq, hk, mul_comm t e.1]
  · intro t ht ht'
    obtain ⟨_, k, hk⟩ := ht'
    exact avoid _ (Or.inr ⟨t, ht,rfl⟩) k hk

/-- For two continuous shifted splines whose grid hits are disjoint, the
    larger of their distances to the grid is uniformly positive. -/
theorem pair_margin (p q : ℝ → ℝ) (a b : ℝ)
    (hp : ContinuousOn p seg) (hq : ContinuousOn q seg)
    (hdis : Disjoint (Hit p a) (Hit q b)) :
    ∃ η > 0, ∀ t ∈ seg, η ≤ max (gridDist (p t-a)) (gridDist (q t-b)) := by
  let F := fun t => max (gridDist (p t-a)) (gridDist (q t-b))
  have hc : ContinuousOn F seg :=
    (gridDist_cont.comp_continuousOn (hp.sub continuousOn_const)).sup
    (gridDist_cont.comp_continuousOn (hq.sub continuousOn_const))
  have hs : IsCompact seg := isCompact_Icc
  have hne : seg.Nonempty := ⟨0, by simp [seg]⟩
  obtain ⟨t, ht, hmin⟩ := hs.exists_isMinOn hne hc
  refine ⟨F t, ?_, fun s hs => hmin hs⟩
  by_contra! hh
  have hp0 : gridDist (p t-a) = 0 := le_antisymm ((le_max_left _ _).trans hh) (gridDist_bound _).1
  have hq0 : gridDist (q t-b) = 0 := le_antisymm ((le_max_right _ _).trans hh) (gridDist_bound _).1
  obtain ⟨i,hi⟩ := (gridDist_zero_iff _).mp hp0
  obtain ⟨j,hj⟩ := (gridDist_zero_iff _).mp hq0
  exact (Set.disjoint_left.mp hdis) (show t ∈ Hit p a from ⟨ht,i,by linarith⟩)
    (show t ∈ Hit q b from ⟨ht,j,by linarith⟩)

/-- Three phases, uniformly separated pairwise at each parameter, with
    no lower bound required on the chosen transition-band width. -/
theorem stagger (p q s : ℝ → ℝ) (hp : LineCover p) (hq : LineCover q) (hs : LineCover s)
    (cp : ContinuousOn p seg) (cq : ContinuousOn q seg) (cs : ContinuousOn s seg) :
    ∃ a ∈ Ioo (0:ℝ) 1, ∃ b ∈ Ioo (0:ℝ) 1, ∃ c ∈ Ioo (0:ℝ) 1, ∃ ω > 0, ω < 1/2 ∧
    ∀ t ∈ seg, (ω ≤ gridDist (p t-a) ∨ ω ≤ gridDist (q t-b)) ∧
      (ω ≤ gridDist (p t-a) ∨ ω ≤ gridDist (s t-c)) ∧
      (ω ≤ gridDist (q t-b) ∨ ω ≤ gridDist (s t-c)) := by
  obtain ⟨a,ha,hA,_⟩ := fresh_grid p hp ∅ countable_empty
  obtain ⟨b,hb,hB,hdab⟩ := fresh_grid q hq _ hA
  obtain ⟨c,hc,_,hdc⟩ := fresh_grid s hs _ (hA.union hB)
  obtain ⟨u,hu,hu'⟩ := pair_margin p q a b cp cq hdab
  obtain ⟨v,hv,hv'⟩ := pair_margin p s a c cp cs (hdc.mono_left subset_union_left)
  obtain ⟨w,hw,hw'⟩ := pair_margin q s b c cq cs (hdc.mono_left subset_union_right)
  let ω := min (1/4 : ℝ) (min u (min v w))
  have hω : 0 < ω := lt_min (by norm_num) (lt_min hu (lt_min hv hw))
  refine ⟨a,ha,b,hb,c,hc,ω,hω,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  intro t ht
  have h₀ : ω ≤ min u (min v w) := min_le_right _ _
  exact ⟨le_max_iff.mp ((h₀.trans (min_le_left _ _)).trans (hu' t ht)),
    le_max_iff.mp ((h₀.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hv' t ht)),
    le_max_iff.mp ((h₀.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hw' t ht))⟩

end CW4.Upper
