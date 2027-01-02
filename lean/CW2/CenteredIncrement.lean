import CW2.FastReadout
import CW2.Corner

noncomputable section
namespace CW2.Stability

/-- Increments of the same fixed leaky activation. Subtract the centerline
value before rescaling; uniform convergence of maps alone is insufficient. -/
def rhoIncrement (α a b : ℝ) := rho α (a+b)-rho α a

def normalizedRhoIncrement (α ε a b : ℝ) := rhoIncrement α a (ε*b)/ε

theorem rhoIncrement_global {α : ℝ} (ha : 0 < α) (hb : α < 1) (a a' b b' : ℝ) :
    |rhoIncrement α a b-rhoIncrement α a' b'| ≤ |b-b'|+2*|a-a'| := by
  have h₁ := FastReadout.rho_lip ha hb (a+b) (a'+b')
  have h₂ := FastReadout.rho_lip ha hb a a'
  have h₃ := abs_add_le (a-a') (b-b')
  have h₄ := abs_add_le (rho α (a+b)-rho α (a'+b')) (-(rho α a-rho α a'))
  rw [abs_neg] at h₄
  have he : rhoIncrement α a b-rhoIncrement α a' b' =
      (rho α (a+b)-rho α (a'+b'))+(-(rho α a-rho α a')) := by unfold rhoIncrement; ring
  rw [he]
  rw [show a+b-(a'+b')=a-a'+(b-b') by ring] at h₁
  linarith only [h₁,h₂,h₃,h₄]

theorem rhoIncrement_same_branch {α a a' b b' : ℝ} (ha : 0 < α) (hb : α < 1)
    (h : (0 ≤ a ∧ 0 ≤ a' ∧ 0 ≤ a+b ∧ 0 ≤ a'+b') ∨
      (a ≤ 0 ∧ a' ≤ 0 ∧ a+b ≤ 0 ∧ a'+b' ≤ 0)) :
    |rhoIncrement α a b-rhoIncrement α a' b'| ≤ |b-b'| := by
  rcases h with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
  · simp only [rhoIncrement,rho_of_nonneg hb.le h1,rho_of_nonneg hb.le h2,
      rho_of_nonneg hb.le h3,rho_of_nonneg hb.le h4,add_sub_cancel_left]
    exact le_rfl
  · simp only [rhoIncrement,rho_of_nonpos hb.le h1,rho_of_nonpos hb.le h2,
      rho_of_nonpos hb.le h3,rho_of_nonpos hb.le h4]
    rw [show α*(a+b)-α*a-(α*(a'+b')-α*a')=α*(b-b') by ring,abs_mul,abs_of_pos ha]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.le

/-- Relative centerline accuracy handles even points at distance O(ε) from
an activation cut. No derivative of rho at the cut is used. -/
theorem rhoIncrement_relative {α δ a a' b b' M : ℝ} (ha : 0 < α) (hb : α < 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hM : 0 ≤ M)
    (hrel : |a'-a| ≤ δ*|a|) (hu : |b| ≤ M) (hv : |b'| ≤ M) :
    |rhoIncrement α a b-rhoIncrement α a' b'| ≤ |b-b'|+4*δ*M := by
  rw [abs_sub_comm a' a] at hrel
  by_cases hn : |a| ≤ 2*M
  · have h := rhoIncrement_global ha hb a a' b b'
    have hh := mul_le_mul_of_nonneg_left hn hd
    linarith only [h,hrel,hh]
  have hn' : 2*M < |a| := lt_of_not_ge hn
  obtain ⟨hs1,hs2⟩ := abs_le.mp hrel
  obtain ⟨hu1,hu2⟩ := abs_le.mp hu
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  have hfar : (0 ≤ a ∧ 0 ≤ a' ∧ 0 ≤ a+b ∧ 0 ≤ a'+b') ∨
      (a ≤ 0 ∧ a' ≤ 0 ∧ a+b ≤ 0 ∧ a'+b' ≤ 0) := by
    rcases le_total 0 a with hpos|hneg
    · rw [abs_of_nonneg hpos] at hn' hs1 hs2
      have hda := mul_le_mul_of_nonneg_right hd' hpos
      left; refine ⟨hpos,?_,?_,?_⟩ <;>
        linarith only [hn',hpos,hda,hs2,hM,hu1,hu2,hv1,hv2]
    · rw [abs_of_nonpos hneg] at hn' hs1 hs2
      have hda := mul_le_mul_of_nonneg_right hd' (neg_nonneg.mpr hneg)
      right; refine ⟨hneg,?_,?_,?_⟩ <;>
        linarith only [hn',hneg,hda,hs1,hM,hu1,hu2,hv1,hv2]
  exact (rhoIncrement_same_branch ha hb hfar).trans (le_add_of_nonneg_right (by positivity))

/-- Normalized centered-increment stability, uniform at the kink. -/
theorem normalizedRhoIncrement_relative {α ε δ a a' b b' M : ℝ}
    (ha : 0 < α) (hb : α < 1) (hε : 0 < ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hM : 0 ≤ M) (hrel : |a'-a| ≤ δ*|a|) (hu : |b| ≤ M) (hv : |b'| ≤ M) :
    |normalizedRhoIncrement α ε a' b'-normalizedRhoIncrement α ε a b| ≤
      |b'-b|+4*δ*M := by
  have h₁ : |ε*b| ≤ ε*M := by rw [abs_mul,abs_of_pos hε]; gcongr
  have h₂ : |ε*b'| ≤ ε*M := by rw [abs_mul,abs_of_pos hε]; gcongr
  have h := rhoIncrement_relative ha hb hd hd' (mul_nonneg hε.le hM) hrel h₁ h₂
  rw [abs_sub_comm (rhoIncrement α a (ε*b)) _,show ε*b-ε*b'=ε*(b-b') by ring,
    abs_mul,abs_of_pos hε,abs_sub_comm b b'] at h
  unfold normalizedRhoIncrement
  rw [←sub_div,abs_div,abs_of_pos hε]
  apply (div_le_iff₀ hε).2
  calc
    _ ≤ ε*|b'-b|+4*δ*(ε*M) := h
    _ = _ := by ring

/-- Pair-coordinate form, in the product metric (maximum coordinate error). -/
def normalizedAct (α ε : ℝ) (a b : Point) : Point :=
  (normalizedRhoIncrement α ε a.1 b.1,normalizedRhoIncrement α ε a.2 b.2)

theorem normalizedAct_relative {α ε δ M : ℝ} (ha : 0 < α) (hb : α < 1)
    (hε : 0 < ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hM : 0 ≤ M) (a a' b b' : Point)
    (h1 : |a'.1-a.1| ≤ δ*|a.1|) (h2 : |a'.2-a.2| ≤ δ*|a.2|)
    (hu : |b.1| ≤ M ∧ |b.2| ≤ M) (hv : |b'.1| ≤ M ∧ |b'.2| ≤ M) :
    dist (normalizedAct α ε a' b') (normalizedAct α ε a b) ≤ dist b' b+4*δ*M := by
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_le
  · exact (normalizedRhoIncrement_relative ha hb hε hd hd' hM h1 hu.1 hv.1).trans
      (add_le_add_right (le_max_left _ _) _)
  · exact (normalizedRhoIncrement_relative ha hb hε hd hd' hM h2 hu.2 hv.2).trans
      (add_le_add_right (le_max_right _ _) _)

/-- A simple absolute row-sum bound for the linear part of an affine map.
The bias has no role in centered increments or inverse Lipschitz constants. -/
def matrixBudget (A : Affine) : ℝ := max (|A.a|+|A.b|) (|A.c|+|A.d|)
def linearPart (A : Affine) : Affine := ⟨A.a,A.b,A.c,A.d,0,0⟩
def matrixDifference (A B : Affine) : Affine := ⟨A.a-B.a,A.b-B.b,A.c-B.c,A.d-B.d,0,0⟩

theorem matrixBudget_nonneg (A : Affine) : 0 ≤ matrixBudget A :=
  (by positivity : 0 ≤ |A.a|+|A.b|).trans (le_max_left _ _)

@[simp] theorem matrixBudget_linearPart (A : Affine) : matrixBudget (linearPart A)=matrixBudget A := rfl

theorem affine_dist_le (A : Affine) (x y : Point) :
    dist (A.run x) (A.run y) ≤ matrixBudget A*dist x y := by
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  let M := max |x.1-y.1| |x.2-y.2|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  apply max_le
  · change |A.a*x.1+A.b*x.2+A.u-(A.a*y.1+A.b*y.2+A.u)| ≤ matrixBudget A*M
    rw [show A.a*x.1+A.b*x.2+A.u-(A.a*y.1+A.b*y.2+A.u)=A.a*(x.1-y.1)+A.b*(x.2-y.2) by ring]
    calc
      _ ≤ |A.a*(x.1-y.1)|+|A.b*(x.2-y.2)| := abs_add_le _ _
      _ ≤ (|A.a|+|A.b|)*M := by
        rw [abs_mul,abs_mul,add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  · change |A.c*x.1+A.d*x.2+A.v-(A.c*y.1+A.d*y.2+A.v)| ≤ matrixBudget A*M
    rw [show A.c*x.1+A.d*x.2+A.v-(A.c*y.1+A.d*y.2+A.v)=A.c*(x.1-y.1)+A.d*(x.2-y.2) by ring]
    calc
      _ ≤ |A.c*(x.1-y.1)|+|A.d*(x.2-y.2)| := abs_add_le _ _
      _ ≤ (|A.c|+|A.d|)*M := by
        rw [abs_mul,abs_mul,add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hM

/-- Affine maps preserve centered increments exactly. -/
theorem normalizedAffine (A : Affine) (x b : Point) {ε : ℝ} (hε : ε≠0) :
    pScale (1/ε) (pSub (A.run (pAdd x (pScale ε b))) (A.run x))=(linearPart A).run b := by
  apply Prod.ext <;> dsimp [linearPart,Affine.run,pAdd,pSub,pScale] <;> field_simp [hε] <;> ring

theorem linearPart_diff (A B : Affine) (x : Point) :
    pSub ((linearPart A).run x) ((linearPart B).run x)=(matrixDifference A B).run x := by
  apply Prod.ext <;> dsimp [linearPart,matrixDifference,Affine.run,pSub] <;> ring

theorem linearPart_dist_le (A B : Affine) (b b' : Point) :
    dist ((linearPart A).run b) ((linearPart B).run b') ≤
      matrixBudget A*dist b b'+matrixBudget (matrixDifference A B)*dist b' 0 := by
  have h := dist_triangle ((linearPart A).run b) ((linearPart A).run b') ((linearPart B).run b')
  have h1 := affine_dist_le (linearPart A) b b'
  rw [matrixBudget_linearPart] at h1
  have h2 := affine_dist_le (matrixDifference A B) b' 0
  have hzero : (matrixDifference A B).run 0=0 := by apply Prod.ext <;> simp [matrixDifference,Affine.run]
  rw [hzero] at h2
  have hd : dist ((linearPart A).run b') ((linearPart B).run b') = dist ((matrixDifference A B).run b') 0 := by
    have he := linearPart_diff A B b'
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |(pSub ((linearPart A).run b') ((linearPart B).run b')).1|
      |(pSub ((linearPart A).run b') ((linearPart B).run b')).2| = _
    rw [he]; simp
  rw [hd] at h
  exact h.trans (add_le_add h1 h2)

/-- The inverse fixed activation is globally Lipschitz, with constant 1/α. -/
theorem invRho_lip {α : ℝ} (ha : 0 < α) (hb : α < 1) (x y : ℝ) :
    |invRho α x-invRho α y| ≤ (1/α)*|x-y| := by
  rw [invRho_via_rho ha hb,invRho_via_rho ha hb]
  rw [show -(rho α (-x))/α- -(rho α (-y))/α = (rho α (-y)-rho α (-x))/α by ring,
    abs_div,abs_of_pos ha]
  have h := FastReadout.rho_lip ha hb (-y) (-x)
  rw [show -y- -x=x-y by ring] at h
  simpa [div_eq_mul_inv,mul_comm] using div_le_div_of_nonneg_right h ha.le

theorem cornerCoreInv_dist_le {α : ℝ} (ha : 0 < α) (hb : α < 1) (x y : Point) :
    dist (cornerCoreInv α x) (cornerCoreInv α y) ≤ (1/α)*dist x y := by
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  unfold cornerCoreInv
  apply max_le
  · dsimp
    rw [show -invRho α (-x.1)- -invRho α (-y.1)= -(invRho α (-x.1)-invRho α (-y.1)) by ring,abs_neg]
    have h := invRho_lip ha hb (-x.1) (-y.1)
    rw [show -x.1- -y.1= -(x.1-y.1) by ring,abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  · dsimp
    have h := invRho_lip ha hb (α*x.2) (α*y.2)
    rw [show α*x.2-α*y.2=α*(x.2-y.2) by ring,abs_mul,abs_of_pos ha] at h
    have h' : (1/α)*(α*|x.2-y.2|)=|x.2-y.2| := by field_simp
    rw [h'] at h
    have hi : 1 ≤ 1/α := (le_div_iff₀ ha).2 (by linarith)
    exact h.trans ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hi))

def cornerInvBudget (α : ℝ) (v w : Point) : ℝ :=
  matrixBudget (decode α 0 v w)*((1/α)*matrixBudget (encode α 0 v w))

theorem cornerInvBudget_nonneg {α : ℝ} (ha : 0 < α) (v w : Point) :
    0 ≤ cornerInvBudget α v w := by
  unfold cornerInvBudget
  exact mul_nonneg (matrixBudget_nonneg _) (mul_nonneg (by positivity) (matrixBudget_nonneg _))

theorem cornerInv_dist_le {α : ℝ} (ha : 0 < α) (hb : α < 1) (c v w x y : Point) :
    dist (cornerInv α c v w x) (cornerInv α c v w y) ≤ cornerInvBudget α v w*dist x y := by
  have he (z : Point) : cornerInv α c v w z=(decode α c v w).run (cornerCoreInv α ((encode α c v w).run z)) := by
    simp [cornerInv,decode_eval,encode_eval]
  rw [he,he]
  have h1 := affine_dist_le (decode α c v w) (cornerCoreInv α ((encode α c v w).run x))
    (cornerCoreInv α ((encode α c v w).run y))
  have h2 := cornerCoreInv_dist_le ha hb ((encode α c v w).run x) ((encode α c v w).run y)
  have h3 := affine_dist_le (encode α c v w) x y
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1/α by positivity)
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h4) (matrixBudget_nonneg (decode α c v w))
  have hd : matrixBudget (decode α c v w)=matrixBudget (decode α 0 v w) := rfl
  have hc : matrixBudget (encode α c v w)=matrixBudget (encode α 0 v w) := rfl
  rw [hd,hc] at h5
  exact h1.trans (h5.trans (by unfold cornerInvBudget; rw [mul_assoc,←mul_assoc (1/α)]))

/-- Stability under finite compositions, with one common radius and one
uniform inverse Lipschitz constant. -/
def word (fs : List (ℝ→Point→Point)) (ε : ℝ) : Point→Point :=
  match fs with
  | [] => id
  | f::rs => f ε ∘ word rs ε

theorem word_uniform_lip (fs : List (ℝ→Point→Point))
    (h : ∀ f∈fs, ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ ε, |ε| < r → ∀ x y,
      dist (f ε x) (f ε y) ≤ L*dist x y) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ ε, |ε| < r → ∀ x y,
      dist (word fs ε x) (word fs ε y) ≤ L*dist x y := by
  induction fs with
  | nil => exact ⟨1,1,zero_lt_one,zero_lt_one,by simp [word]⟩
  | cons f fs ih =>
    obtain ⟨r,L,hr,hL,hf⟩ := h f List.mem_cons_self
    obtain ⟨s,M,hs,hM,hrest⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    refine ⟨min r s,L*M,lt_min hr hs,mul_pos hL hM,?_⟩
    intro ε hε x y
    have h1 := hf ε (hε.trans_le (min_le_left _ _)) (word fs ε x) (word fs ε y)
    have h2 := hrest ε (hε.trans_le (min_le_right _ _)) x y
    simpa [word,mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left h2 hL.le)

/-- A normalized point increment is taken relative to the centerline,
not relative to the origin. The composition formula is exact. -/
def normalizedIncrement (F : Point→Point) (ε : ℝ) (a b : Point) : Point :=
  pScale (1/ε) (pSub (F (pAdd a (pScale ε b))) (F a))

theorem normalizedIncrement_affine (A : Affine) {ε : ℝ} (hε : ε≠0) (a b : Point) :
    normalizedIncrement A.run ε a b=(linearPart A).run b := normalizedAffine A a b hε

theorem normalizedIncrement_comp (F G : Point→Point) {ε : ℝ} (hε : ε≠0) (a b : Point) :
    normalizedIncrement (G ∘ F) ε a b=
      normalizedIncrement G ε (F a) (normalizedIncrement F ε a b) := by
  unfold normalizedIncrement
  have he : pAdd (F a) (pScale ε (pScale (1/ε) (pSub (F (pAdd a (pScale ε b))) (F a)))) =
      F (pAdd a (pScale ε b)) := by
    apply Prod.ext <;> dsimp [pAdd,pScale,pSub] <;> field_simp [hε] <;> ring
  rw [he]; rfl

def actPoint (α : ℝ) (z : Point) : Point := (rho α z.1,rho α z.2)

theorem normalizedIncrement_act (α ε : ℝ) (a b : Point) :
    normalizedIncrement (actPoint α) ε a b=normalizedAct α ε a b := by
  apply Prod.ext <;> dsimp [normalizedIncrement,actPoint,normalizedAct,normalizedRhoIncrement,
    rhoIncrement,pScale,pAdd,pSub] <;> ring

theorem normalizedRhoIncrement_abs {α ε : ℝ} (ha : 0 < α) (hb : α < 1) (hε : 0 < ε)
    (a b : ℝ) : |normalizedRhoIncrement α ε a b| ≤ |b| := by
  unfold normalizedRhoIncrement rhoIncrement
  rw [abs_div,abs_of_pos hε]
  apply (div_le_iff₀ hε).2
  have h := FastReadout.rho_lip ha hb (a+ε*b) a
  rw [show a+ε*b-a=ε*b by ring,abs_mul,abs_of_pos hε] at h
  simpa [mul_comm] using h

theorem normalizedAct_dist_zero {α ε : ℝ} (ha : 0 < α) (hb : α < 1) (hε : 0 < ε)
    (a b : Point) : dist (normalizedAct α ε a b) 0 ≤ dist b 0 := by
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq]
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero]
  exact max_le_max (normalizedRhoIncrement_abs ha hb hε a.1 b.1)
    (normalizedRhoIncrement_abs ha hb hε a.2 b.2)

theorem linearPart_dist_zero (A : Affine) (b : Point) :
    dist ((linearPart A).run b) 0 ≤ matrixBudget A*dist b 0 := by
  have h := affine_dist_le (linearPart A) b 0
  have he : (linearPart A).run 0=0 := by apply Prod.ext <;> simp [linearPart,Affine.run]
  rwa [he,matrixBudget_linearPart] at h

/-- The actual centered increment of a single ordinary width-two layer is
bounded by the two affine row-sum constants. -/
theorem normalizedIncrement_oneLayer_bound {α ε : ℝ} (ha : 0 < α) (hb : α < 1)
    (hε : 0 < ε) (A B : Affine) (a b : Point) :
    dist (normalizedIncrement (oneLayer α A B) ε a b) 0 ≤
      matrixBudget B*(matrixBudget A*dist b 0) := by
  have he : oneLayer α A B=B.run ∘ (actPoint α ∘ A.run) := rfl
  rw [he,normalizedIncrement_comp _ _ hε.ne',normalizedIncrement_comp _ _ hε.ne',
    normalizedIncrement_affine _ hε.ne',normalizedIncrement_affine _ hε.ne',normalizedIncrement_act]
  exact (linearPart_dist_zero B _).trans (mul_le_mul_of_nonneg_left
    ((normalizedAct_dist_zero ha hb hε _ _).trans (linearPart_dist_zero A b)) (matrixBudget_nonneg _))

/-- Quantitative one-layer propagation. All hypotheses are bounds on the
actual affine coefficients and the two scalar centerline preactivations. -/
theorem normalizedIncrement_oneLayer_relative {α ε δ K M : ℝ} (ha : 0 < α) (hb : α < 1)
    (hε : 0 < ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (A A' B B' : Affine) (a a' b b' : Point)
    (hA : matrixBudget A ≤ K) (hA' : matrixBudget A' ≤ K)
    (hB : matrixBudget B ≤ K) (hB' : matrixBudget B' ≤ K)
    (hDA : matrixBudget (matrixDifference A' A) ≤ δ)
    (hDB : matrixBudget (matrixDifference B' B) ≤ δ)
    (hu : dist b 0 ≤ M) (hv : dist b' 0 ≤ M)
    (hr1 : |(A'.run a').1-(A.run a).1| ≤ δ*|(A.run a).1|)
    (hr2 : |(A'.run a').2-(A.run a).2| ≤ δ*|(A.run a).2|) :
    dist (normalizedIncrement (oneLayer α A' B') ε a' b')
      (normalizedIncrement (oneLayer α A B) ε a b) ≤
      K*K*dist b' b+(2*K+4*K*K)*M*δ := by
  have he : oneLayer α A B=B.run ∘ (actPoint α ∘ A.run) := rfl
  have he' : oneLayer α A' B'=B'.run ∘ (actPoint α ∘ A'.run) := rfl
  rw [he,he']
  simp only [normalizedIncrement_comp _ _ hε.ne',normalizedIncrement_affine _ hε.ne',normalizedIncrement_act]
  let u := (linearPart A).run b
  let u' := (linearPart A').run b'
  let v := normalizedAct α ε (A.run a) u
  let v' := normalizedAct α ε (A'.run a') u'
  change dist ((linearPart B').run v') ((linearPart B).run v) ≤ _
  have hU : dist u 0 ≤ K*M := (linearPart_dist_zero A b).trans
    (mul_le_mul hA hu (dist_nonneg) hK)
  have hU' : dist u' 0 ≤ K*M := (linearPart_dist_zero A' b').trans
    (mul_le_mul hA' hv (dist_nonneg) hK)
  have hUdiff : dist u' u ≤ K*dist b' b+δ*M := by
    exact (linearPart_dist_le A' A b' b).trans
      (add_le_add (mul_le_mul_of_nonneg_right hA' dist_nonneg) (mul_le_mul hDA hu dist_nonneg hd))
  have pair_bound {z : Point} (hz : dist z 0 ≤ K*M) : |z.1| ≤ K*M ∧ |z.2| ≤ K*M := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero,max_le_iff] at hz
    exact hz
  have hVdiff : dist v' v ≤ K*dist b' b+δ*M+4*δ*(K*M) :=
    (normalizedAct_relative ha hb hε hd hd' (mul_nonneg hK hM) _ _ _ _ hr1 hr2
      (pair_bound hU) (pair_bound hU')).trans (add_le_add_right hUdiff _)
  have hV : dist v 0 ≤ K*M := (normalizedAct_dist_zero ha hb hε _ _).trans hU
  calc
    _ ≤ matrixBudget B'*dist v' v+matrixBudget (matrixDifference B' B)*dist v 0 := linearPart_dist_le B' B v' v
    _ ≤ K*(K*dist b' b+δ*M+4*δ*(K*M))+δ*(K*M) := by
      apply add_le_add
      · exact mul_le_mul hB' hVdiff dist_nonneg hK
      · exact mul_le_mul hDB hV dist_nonneg hd
    _ = _ := by ring

/-- The inverse row-sum budget varies continuously with noncollinear
corner tangents; the center is irrelevant. -/
theorem cornerInvBudget_cont {α : ℝ} (ha : 0 < α) (hb : α < 1) {v w : ℝ→Point}
    (hv : ContinuousAt v 0) (hw : ContinuousAt w 0) (hdet : det2 (v 0) (w 0)≠0) :
    ContinuousAt (fun t => cornerInvBudget α (v t) (w t)) 0 := by
  have hdet' : (v 0).1*(w 0).2-(v 0).2*(w 0).1≠0 := hdet
  have hd : 1/α-α≠0 := (discr_pos ha hb).ne'
  unfold cornerInvBudget matrixBudget encode decode uncoords det2 pAdd pScale
  dsimp
  fun_prop (discharger := first | exact hdet' | exact hd | exact ha.ne' | positivity)

/-- Uniform inverse Lipschitz bounds for a convergent family of nondegenerate
corners; finite compositions then use `word_uniform_lip`. -/
theorem cornerInv_uniform_lip {α : ℝ} (ha : 0 < α) (hb : α < 1) (c v w : ℝ→Point)
    (hv : ContinuousAt v 0) (hw : ContinuousAt w 0) (hdet : det2 (v 0) (w 0)≠0) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ ε, |ε| < r → ∀ x y,
      dist (cornerInv α (c ε) (v ε) (w ε) x) (cornerInv α (c ε) (v ε) (w ε) y) ≤ L*dist x y := by
  have hc := cornerInvBudget_cont ha hb hv hw hdet
  obtain ⟨r,hr,hh⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let L := cornerInvBudget α (v 0) (w 0)+1
  refine ⟨r,L,hr,by dsimp [L]; linarith [cornerInvBudget_nonneg ha (v 0) (w 0)],?_⟩
  intro ε hε x y
  have hd := hh (show dist ε 0 < r by simpa [Real.dist_eq] using hε)
  rw [Real.dist_eq] at hd
  have hL : cornerInvBudget α (v ε) (w ε) ≤ L := by
    dsimp [L]
    linarith [le_abs_self (cornerInvBudget α (v ε) (w ε)-cornerInvBudget α (v 0) (w 0))]
  exact (cornerInv_dist_le ha hb (c ε) (v ε) (w ε) x y).trans
    (mul_le_mul_of_nonneg_right hL dist_nonneg)

/-- Relative centerline control extends from two common-grid vertices to
an entire affine segment with no internal zero of the reference preactivation. -/
theorem relative_interp {δ t a₀ a₁ a₀' a₁' : ℝ} (hd : 0 ≤ δ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h0 : |a₀'-a₀| ≤ δ*|a₀|) (h1 : |a₁'-a₁| ≤ δ*|a₁|)
    (hsgn : (0 ≤ a₀ ∧ 0 ≤ a₁) ∨ (a₀ ≤ 0 ∧ a₁ ≤ 0)) :
    |((1-t)*a₀'+t*a₁')-((1-t)*a₀+t*a₁)| ≤ δ*|((1-t)*a₀+t*a₁)| := by
  have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  rw [show (1-t)*a₀'+t*a₁'-((1-t)*a₀+t*a₁)=(1-t)*(a₀'-a₀)+t*(a₁'-a₁) by ring]
  have h := abs_add_le ((1-t)*(a₀'-a₀)) (t*(a₁'-a₁))
  rw [abs_mul,abs_mul,abs_of_nonneg ht0,abs_of_nonneg ht] at h
  have h' : (1-t)*|a₀'-a₀|+t*|a₁'-a₁| ≤ (1-t)*(δ*|a₀|)+t*(δ*|a₁|) :=
    add_le_add (mul_le_mul_of_nonneg_left h0 ht0) (mul_le_mul_of_nonneg_left h1 ht)
  apply h.trans (h'.trans ?_)
  rcases hsgn with ⟨ha₀,ha₁⟩|⟨ha₀,ha₁⟩
  · rw [abs_of_nonneg ha₀,abs_of_nonneg ha₁,abs_of_nonneg (by positivity)]
    ring_nf
    exact le_rfl
  · rw [abs_of_nonpos ha₀,abs_of_nonpos ha₁,abs_of_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ht0 ha₀) (mul_nonpos_of_nonneg_of_nonpos ht ha₁))]
    ring_nf
    exact le_rfl

/-- Finite vertex values converge relative to their reference values if
zero reference vertices are matched exactly. This is a finite continuity
argument and does not assume a uniform relative error as an extra premise. -/
theorem finite_relative_vertices {ι : Type*} (S : Finset ι) (a : ι→ℝ) (p : ℝ→ι→ℝ)
    (hc : ∀ i∈S, ContinuousAt (fun ε => p ε i) 0)
    (h0 : ∀ i∈S, p 0 i=a i) (R : ℝ) (hR : 0 < R)
    (hz : ∀ i∈S, a i=0 → ∀ ε, |ε| < R → p ε i=0)
    (δ : ℝ) (hδ : 0 < δ) : ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ ε, |ε| < r → ∀ i∈S, |p ε i-a i| ≤ δ*|a i| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨R,hR,le_rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨s,hs,hsR,hS⟩ := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    have hi0 := h0 i (Finset.mem_insert_self _ _)
    by_cases hzero : a i=0
    · refine ⟨s,hs,hsR,?_⟩
      intro ε hε j hj
      rcases Finset.mem_insert.mp hj with hjEq|hj
      · subst j
        rw [hzero,hz i (Finset.mem_insert_self _ _) hzero ε (hε.trans_le hsR)]
        simp
      · exact hS ε hε j hj
    · let η := δ*|a i|
      have hη : 0 < η := mul_pos hδ (abs_pos.mpr hzero)
      obtain ⟨t,ht,hsmall⟩ := Metric.continuousAt_iff.mp (hc i (Finset.mem_insert_self _ _)) η hη
      refine ⟨min s t,lt_min hs ht,(min_le_left _ _).trans hsR,?_⟩
      intro ε hε j hj
      rcases Finset.mem_insert.mp hj with hjEq|hj
      · subst j
        have h := hsmall (show dist ε 0 < t by simpa [Real.dist_eq] using hε.trans_le (min_le_right s t))
        rw [Real.dist_eq,hi0] at h
        exact h.le
      · exact hS ε (hε.trans_le (min_le_left _ _)) j hj

/-- A pair of ordinary one-layer affine factors. There is no semantic
certificate field: all bounds used below are separate verifiable premises. -/
structure LayerPair where
  A : Affine
  B : Affine
  A' : Affine
  B' : Affine

def LayerPair.ref (α : ℝ) (p : LayerPair) : Point→Point := oneLayer α p.A p.B
def LayerPair.alt (α : ℝ) (p : LayerPair) : Point→Point := oneLayer α p.A' p.B'

def LayerPair.bounded (K δ : ℝ) (p : LayerPair) : Prop :=
  matrixBudget p.A ≤ K ∧ matrixBudget p.A' ≤ K ∧ matrixBudget p.B ≤ K ∧ matrixBudget p.B' ≤ K ∧
    matrixBudget (matrixDifference p.A' p.A) ≤ δ ∧ matrixBudget (matrixDifference p.B' p.B) ≤ δ

def LayerPair.baseAligned (δ : ℝ) (p : LayerPair) (a a' : Point) : Prop :=
  |(p.A'.run a').1-(p.A.run a).1| ≤ δ*|(p.A.run a).1| ∧
    |(p.A'.run a').2-(p.A.run a).2| ≤ δ*|(p.A.run a).2|

def refChain (α : ℝ) : List LayerPair → Point→Point
  | [] => id
  | p::ps => refChain α ps ∘ p.ref α

def altChain (α : ℝ) : List LayerPair → Point→Point
  | [] => id
  | p::ps => altChain α ps ∘ p.alt α

def matchedBases (α δ : ℝ) : List LayerPair → Point → Point → Prop
  | [],_,_ => True
  | p::ps,a,a' => p.baseAligned δ a a' ∧ matchedBases α δ ps (p.ref α a) (p.alt α a')

def chainError (K : ℝ) : ℕ→ℝ
  | 0 => 0
  | n+1 => (K*K)^n*(2*K+4*K*K)+(K*K)*chainError K n

theorem chainError_nonneg {K : ℝ} (hK : 0 ≤ K) (n : ℕ) : 0 ≤ chainError K n := by
  induction n with
  | zero => simp [chainError]
  | succ n ih => rw [chainError]; positivity

@[simp] theorem normalizedIncrement_id {ε : ℝ} (hε : ε≠0) (a b : Point) :
    normalizedIncrement id ε a b=b := by
  apply Prod.ext <;> dsimp [normalizedIncrement,pAdd,pSub,pScale] <;> field_simp [hε] <;> ring

/-- Finite layer stability has an explicit coefficient depending on the
number of layers and matrix bounds only. No tolerance enters the depth. -/
theorem normalized_chain_relative {α ε δ K M : ℝ} (ha : 0 < α) (hb : α < 1)
    (hε : 0 < ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (ps : List LayerPair) (a a' b b' : Point)
    (hcoeff : ∀ p∈ps,p.bounded K δ) (hbase : matchedBases α δ ps a a')
    (hu : dist b 0 ≤ M) (hv : dist b' 0 ≤ M) :
    dist (normalizedIncrement (altChain α ps) ε a' b') (normalizedIncrement (refChain α ps) ε a b) ≤
      (K*K)^ps.length*dist b' b+chainError K ps.length*M*δ := by
  induction ps generalizing a a' b b' M with
  | nil => simp [altChain,refChain,normalizedIncrement_id hε.ne',chainError]
  | cons p ps ih =>
    obtain ⟨hA,hA',hB,hB',hDA,hDB⟩ := hcoeff p List.mem_cons_self
    obtain ⟨⟨hr1,hr2⟩,hrest⟩ := hbase
    let u := normalizedIncrement (p.ref α) ε a b
    let u' := normalizedIncrement (p.alt α) ε a' b'
    have hu' : dist u 0 ≤ K*K*M := by
      calc
        _ ≤ matrixBudget p.B*(matrixBudget p.A*dist b 0) := normalizedIncrement_oneLayer_bound ha hb hε p.A p.B a b
        _ ≤ K*(K*M) := mul_le_mul hB (mul_le_mul hA hu dist_nonneg hK) (mul_nonneg (matrixBudget_nonneg p.A) dist_nonneg) hK
        _ = _ := by ring
    have hv' : dist u' 0 ≤ K*K*M := by
      calc
        _ ≤ matrixBudget p.B'*(matrixBudget p.A'*dist b' 0) := normalizedIncrement_oneLayer_bound ha hb hε p.A' p.B' a' b'
        _ ≤ K*(K*M) := mul_le_mul hB' (mul_le_mul hA' hv dist_nonneg hK) (mul_nonneg (matrixBudget_nonneg p.A') dist_nonneg) hK
        _ = _ := by ring
    have hstep : dist u' u ≤ K*K*dist b' b+(2*K+4*K*K)*M*δ :=
      normalizedIncrement_oneLayer_relative ha hb hε hd hd' hK hM p.A p.A' p.B p.B' a a' b b'
        hA hA' hB hB' hDA hDB hu hv hr1 hr2
    have hh := ih (mul_nonneg (mul_nonneg hK hK) hM) (p.ref α a) (p.alt α a') u u'
      (fun q hq => hcoeff q (List.mem_cons_of_mem _ hq)) hrest hu' hv'
    rw [altChain,refChain,normalizedIncrement_comp _ _ hε.ne',normalizedIncrement_comp _ _ hε.ne']
    calc
      _ ≤ (K*K)^ps.length*dist u' u+chainError K ps.length*(K*K*M)*δ := hh
      _ ≤ (K*K)^ps.length*(K*K*dist b' b+(2*K+4*K*K)*M*δ)+chainError K ps.length*(K*K*M)*δ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hstep (by positivity)) _
      _ = _ := by simp [chainError,pow_succ]; ring

end CW2.Stability
