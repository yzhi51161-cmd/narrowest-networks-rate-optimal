import CW2.CenteredIncrement

noncomputable section
namespace CW2.Stability

/-- Product metric homogeneity, including negative scalar multiples. -/
theorem pScale_dist (t : ℝ) (x y : Point) : dist (pScale t x) (pScale t y)=|t| *dist x y := by
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  change max |t*x.1-t*y.1| |t*x.2-t*y.2|=|t| *max |x.1-y.1| |x.2-y.2|
  rw [show t*x.1-t*y.1=t*(x.1-y.1) by ring,show t*x.2-t*y.2=t*(x.2-y.2) by ring,
    abs_mul,abs_mul]
  rcases le_total |x.1-y.1| |x.2-y.2| with h|h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h (abs_nonneg t))]
  · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h (abs_nonneg t))]

theorem pSub_dist_right (x y z : Point) : dist (pSub x z) (pSub y z)=dist x y := by
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  change max |x.1-z.1-(y.1-z.1)| |x.2-z.2-(y.2-z.2)|=max |x.1-y.1| |x.2-y.2|
  rw [show x.1-z.1-(y.1-z.1)=x.1-y.1 by ring,show x.2-z.2-(y.2-z.2)=x.2-y.2 by ring]

/-- Matching the entire centerline makes the normalized increment error
exactly the ordinary map error divided by ε. -/
theorem normalizedIncrement_distance {ε : ℝ} (hε : 0 < ε) (F G : Point→Point)
    (a a' b b' : Point) (hcenter : G a'=F a) :
    dist (normalizedIncrement G ε a' b') (normalizedIncrement F ε a b)=
      dist (G (pAdd a' (pScale ε b'))) (F (pAdd a (pScale ε b)))/ε := by
  unfold normalizedIncrement
  rw [hcenter,pScale_dist,pSub_dist_right,abs_div,abs_one,abs_of_pos hε]
  ring

/-- Transfer the centered increment bound through an actual inverse. The
uniform Lipschitz constant is obtained independently from its corner factors. -/
theorem matched_inverse_error {ε L τ : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (F G I : Point→Point) (hI : Function.LeftInverse I G)
    (hLip : ∀ z w, dist (I z) (I w) ≤ L*dist z w)
    (a a' b b' : Point) (hcenter : G a'=F a)
    (herr : dist (normalizedIncrement G ε a' b') (normalizedIncrement F ε a b) ≤ τ) :
    dist (I (F (pAdd a (pScale ε b)))) (pAdd a' (pScale ε b')) ≤ L*ε*τ := by
  have h := normalizedIncrement_distance hε F G a a' b b' hcenter
  rw [h] at herr
  have herr' := (div_le_iff₀ hε).1 herr
  have hstep := hLip (F (pAdd a (pScale ε b))) (G (pAdd a' (pScale ε b')))
  rw [hI,dist_comm (F (pAdd a (pScale ε b)))] at hstep
  exact hstep.trans ((mul_le_mul_of_nonneg_left herr' hL).trans (le_of_eq (by ring)))

/-- The norm of a difference of two affine matrices controls the jump of
their absolute row-sum budgets. -/
theorem matrixBudget_triangle (A' A : Affine) : matrixBudget A' ≤ matrixBudget A+matrixBudget (matrixDifference A' A) := by
  unfold matrixBudget
  apply max_le
  · have h₁ := abs_add_le A.a (A'.a-A.a)
    have h₂ := abs_add_le A.b (A'.b-A.b)
    rw [show A.a+(A'.a-A.a)=A'.a by ring] at h₁
    rw [show A.b+(A'.b-A.b)=A'.b by ring] at h₂
    have h₃ := le_max_left (|A.a|+|A.b|) (|A.c|+|A.d|)
    have h₄ := le_max_left (|(matrixDifference A' A).a|+|(matrixDifference A' A).b|)
      (|(matrixDifference A' A).c|+|(matrixDifference A' A).d|)
    dsimp [matrixDifference] at h₄ ⊢
    linarith only [h₁,h₂,h₃,h₄]
  · have h₁ := abs_add_le A.c (A'.c-A.c)
    have h₂ := abs_add_le A.d (A'.d-A.d)
    rw [show A.c+(A'.c-A.c)=A'.c by ring] at h₁
    rw [show A.d+(A'.d-A.d)=A'.d by ring] at h₂
    have h₃ := le_max_right (|A.a|+|A.b|) (|A.c|+|A.d|)
    have h₄ := le_max_right (|(matrixDifference A' A).a|+|(matrixDifference A' A).b|)
      (|(matrixDifference A' A).c|+|(matrixDifference A' A).d|)
    dsimp [matrixDifference] at h₄ ⊢
    linarith only [h₁,h₂,h₃,h₄]

/-- Linear coefficient continuity is all that is needed for centered
increments. Bias continuity is needed separately for centerline values. -/
def LinearContinuousAt0 (A : ℝ→Affine) : Prop :=
  ContinuousAt (fun t => (A t).a) 0 ∧ ContinuousAt (fun t => (A t).b) 0 ∧
    ContinuousAt (fun t => (A t).c) 0 ∧ ContinuousAt (fun t => (A t).d) 0

theorem matrixBudget_continuousAt0 {A : ℝ→Affine} (h : LinearContinuousAt0 A) :
    ContinuousAt (fun t => matrixBudget (A t)) 0 := by
  rcases h with ⟨ha,hb,hc,hd⟩
  unfold matrixBudget; fun_prop

theorem matrixDiff_continuousAt0 {A : ℝ→Affine} (h : LinearContinuousAt0 A) :
    ContinuousAt (fun t => matrixBudget (matrixDifference (A t) (A 0))) 0 := by
  rcases h with ⟨ha,hb,hc,hd⟩
  unfold matrixBudget matrixDifference; dsimp; fun_prop

@[simp] theorem matrixDiff_self (A : Affine) : matrixBudget (matrixDifference A A)=0 := by
  simp [matrixBudget,matrixDifference]

theorem matrixDiff_radius {A : ℝ→Affine} (h : LinearContinuousAt0 A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, |t| < r → matrixBudget (matrixDifference (A t) (A 0)) ≤ δ := by
  obtain ⟨r,hr,hh⟩ := Metric.continuousAt_iff.mp (matrixDiff_continuousAt0 h) δ hδ
  refine ⟨r,hr,fun t ht => ?_⟩
  have h := hh (show dist t 0 < r by simpa [Real.dist_eq] using ht)
  rw [Real.dist_eq,matrixDiff_self,sub_zero,abs_of_nonneg (matrixBudget_nonneg _)] at h
  exact h.le

/-- One common radius for finitely many converging affine factors; the
matrix bound K can be chosen once, independently of the required closeness. -/
theorem finite_matrix_radius {ι : Type*} (S : Finset ι) (A : ℝ→ι→Affine)
    (hc : ∀ i∈S, LinearContinuousAt0 (fun t => A t i)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ > 0, ∃ r : ℝ, 0 < r ∧ ∀ ε, |ε| < r → ∀ i∈S,
      matrixBudget (A 0 i) ≤ K ∧ matrixBudget (A ε i) ≤ K ∧
        matrixBudget (matrixDifference (A ε i) (A 0 i)) ≤ δ := by
  classical
  induction S using Finset.induction_on with
  | empty => refine ⟨1,le_rfl,fun δ hδ => ⟨1,zero_lt_one,?_⟩⟩; simp
  | @insert i S hi ih =>
    obtain ⟨K,hK,hRest⟩ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    let K' := max K (matrixBudget (A 0 i)+1)
    refine ⟨K',hK.trans (le_max_left _ _),?_⟩
    intro δ hδ
    obtain ⟨r,hr,hRad⟩ := hRest δ hδ
    obtain ⟨s,hs,hNew⟩ := matrixDiff_radius (hc i (Finset.mem_insert_self _ _)) (lt_min hδ zero_lt_one)
    refine ⟨min r s,lt_min hr hs,?_⟩
    intro ε hε j hj
    rcases Finset.mem_insert.mp hj with hj|hj
    · subst j
      have hh := hNew ε (hε.trans_le (min_le_right _ _))
      refine ⟨(le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _),?_,hh.trans (min_le_left _ _)⟩
      have ht := matrixBudget_triangle (A ε i) (A 0 i)
      have h1 : matrixBudget (matrixDifference (A ε i) (A 0 i)) ≤ 1 := hh.trans (min_le_right _ _)
      exact (ht.trans (add_le_add_left h1 _)).trans (le_max_right _ _)
    · obtain ⟨h1,h2,h3⟩ := hRad ε (hε.trans_le (min_le_left _ _)) j hj
      exact ⟨h1.trans (le_max_left _ _),h2.trans (le_max_left _ _),h3⟩

/-- If the initial normalized perturbations differ by at most δM, all
finite aligned layers produce a uniform error bounded by a constant times δ. -/
theorem normalized_chain_small {α ε δ K M : ℝ} (ha : 0 < α) (hb : α < 1)
    (hε : 0 < ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (ps : List LayerPair) (a a' b b' : Point)
    (hcoeff : ∀ p∈ps,p.bounded K δ) (hbase : matchedBases α δ ps a a')
    (hu : dist b 0 ≤ M) (hv : dist b' 0 ≤ M) (hdiff : dist b' b ≤ δ*M) :
    dist (normalizedIncrement (altChain α ps) ε a' b') (normalizedIncrement (refChain α ps) ε a b) ≤
      ((K*K)^ps.length+chainError K ps.length)*M*δ := by
  have h := normalized_chain_relative ha hb hε hd hd' hK hM ps a a' b b' hcoeff hbase hu hv
  exact h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hdiff (by positivity)) _).trans (le_of_eq (by ring)))

end CW2.Stability
