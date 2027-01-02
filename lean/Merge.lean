import CW4
import CW2.PiecewiseAffine
import CW2.PlaneToScalar
import CW2.SmoothBall

noncomputable section
namespace Merge
open Set

def ScalarMain : Prop := ∃ C : ℝ, 0<C ∧ ∀ (f : ℝ→ℝ), CW2.Dyadic.InBall f → ∀ L : ℕ, 1≤L →
    (∀ α : ℝ, 0<α → α<1 → ∃ φ : CW2.ScalarNet, φ.depth≤L ∧
       ∀ x∈CW2.Dyadic.interval, |φ.eval α x-f x|≤C/(L:ℝ)^4) ∧
    (∃ P : ℝ→ℝ, CW2.ContinuousPiecewiseAffine P ∧
       (∀ x∈CW2.Dyadic.interval, |P x-f x|≤C/(L:ℝ)^4) ∧
       ∀ α : ℝ, 0<α → α<1 → ∀ K : Set CW2.Point, IsCompact K →
         (∀ z∈K, z.1∈CW2.Dyadic.interval) → ∀ δ : ℝ, 0<δ →
         ∃ Φ : CW2.Net, Φ.depth≤L ∧ ∀ z∈K, CW2.planeError (Φ.eval α z) (z.1,z.2+P z.1)<δ)

theorem inBall {f : ℝ→ℝ} (h : CW4.UnitC2 f) : CW2.Dyadic.InBall f := by
  obtain ⟨d,e,he,H⟩ := h
  have hu : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc_zero_one
  have h1 : ∀ x ∈ Icc (0:ℝ) 1, CW2.Dyadic.d1 f x = d x :=
    fun x hx => (H x hx).1.derivWithin (hu x hx)
  have h2 : ∀ x ∈ Icc (0:ℝ) 1, CW2.Dyadic.d2 f x = e x := fun x hx => by
    have h3 : HasDerivWithinAt (CW2.Dyadic.d1 f) (e x) (Icc 0 1) x :=
      (H x hx).2.1.congr h1 (h1 x hx)
    exact h3.derivWithin (hu x hx)
  refine ⟨?_, fun x hx => ?_⟩
  · have c1 : ContDiffOn ℝ 1 d (Icc (0:ℝ) 1) := by
      rw [show (1:WithTop ℕ∞) = 0+1 from (zero_add 1).symm, contDiffOn_succ_iff_derivWithin hu]
      refine ⟨fun x hx => (H x hx).2.1.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact he.congr fun x hx => (H x hx).2.1.derivWithin (hu x hx)
    show ContDiffOn ℝ 2 f (Icc (0:ℝ) 1)
    rw [show (2:WithTop ℕ∞) = 1+1 from one_add_one_eq_two.symm, contDiffOn_succ_iff_derivWithin hu]
    exact ⟨fun x hx => (H x hx).1.differentiableWithinAt, by simp, c1.congr h1⟩
  · rw [h1 x hx, h2 x hx]; exact (H x hx).2.2

theorem spline {P : ℝ→ℝ} (h : CW2.ContinuousPiecewiseAffine P) : CW4.SplineOn P := by
  classical
  obtain ⟨hc,l,hl⟩ := h
  refine ⟨hc.continuousOn, ?_⟩
  let T : Finset ℝ := insert 0 (insert 1 l.toFinset)
  have key : ∀ q : ℝ×ℝ, ∃ r : ℝ×ℝ, q.1 ≤ q.2 → (∀ k∈l, k≤q.1 ∨ q.2≤k) →
      ∀ x∈Icc q.1 q.2, P x = r.1*x+r.2 := by
    intro q
    by_cases h1 : q.1 ≤ q.2 ∧ ∀ k∈l, k≤q.1 ∨ q.2≤k
    · obtain ⟨u,v,huv⟩ := hl q.1 q.2 h1.1 h1.2
      exact ⟨(v,u), fun _ _ x hx => by rw [huv x hx]; ring⟩
    · exact ⟨(0,0), fun a b => absurd ⟨a,b⟩ h1⟩
  choose r hr using key
  refine ⟨(T ×ˢ T).image r, fun t ht => ?_⟩
  have hA : (T.filter (· ≤ t)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨by simp [T], ht.1⟩⟩
  have hB : (T.filter (t ≤ ·)).Nonempty := ⟨1, Finset.mem_filter.2 ⟨by simp [T], ht.2⟩⟩
  have ha := Finset.mem_filter.1 ((T.filter (· ≤ t)).max'_mem hA)
  have hb := Finset.mem_filter.1 ((T.filter (t ≤ ·)).min'_mem hB)
  refine ⟨r (_,_), Finset.mem_image_of_mem r (Finset.mk_mem_product ha.1 hb.1), ?_⟩
  refine hr (_,_) (ha.2.trans hb.2) (fun k hk => ?_) t ⟨ha.2,hb.2⟩
  have hkT : k ∈ T := by simp [T, hk]
  rcases le_total k t with h | h
  · exact Or.inl (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hkT,h⟩))
  · exact Or.inr (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hkT,h⟩))

def aff (A : CW2.Affine) : CW4.Aff 2 2 :=
  (Matrix.toLin' !![A.a,A.b;A.c,A.d]).toAffineMap + AffineMap.const ℝ (CW4.V 2) ![A.u,A.v]

theorem aff_apply (A : CW2.Affine) (z : CW2.Point) :
    aff A (CW4.vec2 z.1 z.2) = CW4.vec2 (A.run z).1 (A.run z).2 := by
  ext i
  fin_cases i <;>
    simp [aff, CW4.vec2, CW2.Affine.run, Matrix.toLin'_apply] <;> ring

def net (α : ℝ) : CW2.Net → CW4.Net α 2 2
  | .out A => .out (aff A)
  | .layer A N => .layer (aff A) (net α N)

theorem net_eval (α : ℝ) (N : CW2.Net) (z : CW2.Point) :
    (net α N).eval (CW4.vec2 z.1 z.2) = CW4.vec2 (N.eval α z).1 (N.eval α z).2 := by
  induction N generalizing z with
  | out A => exact aff_apply A z
  | layer A N ih =>
    have h : CW4.act α (CW4.vec2 (A.run z).1 (A.run z).2) =
        CW4.vec2 (CW2.rho α (A.run z).1) (CW2.rho α (A.run z).2) := by
      ext i; fin_cases i <;> rfl
    simp only [net, CW4.Net.eval, aff_apply, h, CW2.Net.eval]
    exact ih (CW2.rho α (A.run z).1, CW2.rho α (A.run z).2)

theorem net_width (α : ℝ) (N : CW2.Net) : CW4.ExactWidth 2 (net α N) := by
  induction N with
  | out A => intro d hd; simp [net, CW4.Net.widths] at hd
  | layer A N ih =>
    intro d hd
    simp only [net, CW4.Net.widths, List.mem_cons] at hd
    exact hd.elim id (ih d)

theorem net_depth (α : ℝ) (N : CW2.Net) : (net α N).depth = N.depth := by
  induction N with
  | out A => rfl
  | layer A N ih => simpa [net, CW4.Net.depth, CW4.Net.widths, CW2.Net.depth] using ih

theorem abs_x_error_le (z w : CW2.Point) : |z.1-w.1| ≤ CW2.planeError z w := by
  unfold CW2.planeError
  rw [← Real.sqrt_sq_eq_abs (z.1-w.1)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem premise (h : ScalarMain) : CW4.CommonSplinePremise := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,fun f hf L hL => ?_⟩
  obtain ⟨-,P,hP,he,hn⟩ := H f (inBall hf) L hL
  refine ⟨P,spline hP,he,fun α ha hb K hK hdom ε hε => ?_⟩
  let g : CW4.V 2 → CW2.Point := fun v => (v 0, v 1)
  have hg : Continuous g := (continuous_apply 0).prodMk (continuous_apply 1)
  obtain ⟨Φ,hd,hΦ⟩ := hn α ha hb (g '' K) (hK.image hg)
    (by rintro _ ⟨v,hv,rfl⟩; exact hdom v hv) ε hε
  refine ⟨net α Φ, net_width α Φ, (net_depth α Φ).trans_le hd, fun v hv j => ?_⟩
  have hv2 : CW4.vec2 (g v).1 (g v).2 = v := by ext i; fin_cases i <;> rfl
  have e := hΦ (g v) ⟨v,hv,rfl⟩
  have ev := net_eval α Φ (g v)
  rw [hv2] at ev
  rw [ev]
  fin_cases j
  · exact (abs_x_error_le _ _).trans_lt e
  · exact (CW2.abs_y_error_le _ _).trans_lt e

/-- Fixed-constant scalar interface, for the explicit multi-output bound. -/
theorem premiseAt {C : ℝ}
    (H : ∀ (f : ℝ→ℝ), CW2.Dyadic.InBall f → ∀ L : ℕ, 1≤L →
      ∃ P : ℝ→ℝ, CW2.ContinuousPiecewiseAffine P ∧
        (∀ x∈CW2.Dyadic.interval, |P x-f x|≤C/(L:ℝ)^4) ∧
        ∀ α : ℝ, 0<α → α<1 → ∀ K : Set CW2.Point, IsCompact K →
          (∀ z∈K, z.1∈CW2.Dyadic.interval) → ∀ δ : ℝ, 0<δ →
          ∃ Φ : CW2.Net, Φ.depth≤L ∧ ∀ z∈K, CW2.planeError (Φ.eval α z) (z.1,z.2+P z.1)<δ) :
    CW4.CommonSplinePremiseAt C := by
  intro f hf L hL
  obtain ⟨P,hP,he,hn⟩ := H f (inBall hf) L hL
  refine ⟨P,spline hP,he,fun α ha hb K hK hdom ε hε => ?_⟩
  let g : CW4.V 2 → CW2.Point := fun v => (v 0, v 1)
  have hg : Continuous g := (continuous_apply 0).prodMk (continuous_apply 1)
  obtain ⟨Φ,hd,hΦ⟩ := hn α ha hb (g '' K) (hK.image hg)
    (by rintro _ ⟨v,hv,rfl⟩; exact hdom v hv) ε hε
  refine ⟨net α Φ, net_width α Φ, (net_depth α Φ).trans_le hd, fun v hv j => ?_⟩
  have hv2 : CW4.vec2 (g v).1 (g v).2 = v := by ext i; fin_cases i <;> rfl
  have e := hΦ (g v) ⟨v,hv,rfl⟩
  have ev := net_eval α Φ (g v)
  rw [hv2] at ev
  rw [ev]
  fin_cases j
  · exact (abs_x_error_le _ _).trans_lt e
  · exact (CW2.abs_y_error_le _ _).trans_lt e

theorem critical_width (h : ScalarMain) : CW4.UpperStatement ∧ CW4.LowerStatement :=
  ⟨CW4.A (premise h).toPlanar, CW4.B⟩

#print axioms critical_width
end Merge
