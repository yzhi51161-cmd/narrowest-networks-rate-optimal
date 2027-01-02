import CW4.Composition

/-! Choose the outer *physical network* first. Its modulus of continuity
    extends approximation off the ideal image without extending the target.
    This is useful even if a scalar shear is available only on a closed strip. -/
noncomputable section
namespace CW4
open Set Metric

theorem Net.continuous_eval {α : ℝ} {i o : ℕ} (n : Net α i o) : Continuous n.eval := by
  induction n with
  | out A => exact A.continuous_of_finiteDimensional
  | layer A t ih =>
    apply ih.comp
    apply continuous_pi
    intro k
    change Continuous fun x => max (A x k) (α*A x k)
    have h : Continuous (fun x => A x k) :=
      (continuous_apply k).comp A.continuous_of_finiteDimensional
    exact h.max (continuous_const.mul h)

/-- For a parameter family of arbitrary type, approximate the specified
    input/output traces uniformly at width w and depth at most d. -/
def Tracks {T : Type*} {i o : ℕ} (α : ℝ) (w d : ℕ) (I : Set T)
    (X : T → V i) (Y : T → V o) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : Net α i o, ExactWidth w n ∧ n.depth ≤ d ∧
    ∀ t ∈ I, ∀ j, |n.eval (X t) j - Y t j| < ε

theorem Tracks.comp {T : Type*} {i j o w d e : ℕ} {α : ℝ} {I : Set T}
    {X : T → V i} {Y : T → V j} {Z : T → V o}
    (hY : IsCompact (Y '' I)) (h₁ : Tracks α w d I X Y)
    (h₂ : Tracks α w e I Y Z) : Tracks α w (d+e) I X Z := by
  intro ε hε
  obtain ⟨q,hqw,hqd,hq⟩ := h₂ (ε/2) (by positivity)
  obtain ⟨r, hr, hC⟩ := hY.exists_isCompact_cthickening
  obtain ⟨s, hs, hu⟩ := uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous q.continuous_eval.continuousOn)
    (ε/2) (by positivity)
  have hmin : 0 < min r s := lt_min hr hs
  obtain ⟨p,hpw,hpd,hp⟩ := h₁ (min r s) hmin
  refine ⟨p.thenNet q, ?_, ?_, fun t ht k => ?_⟩
  · intro v hv
    rw [Net.widths_thenNet, List.mem_append] at hv
    exact hv.elim (hpw v) (hqw v)
  · rw [Net.depth_thenNet]; omega
  · have hy : Y t ∈ Y '' I := ⟨t,ht,rfl⟩
    have hd := (vec_dist_lt hmin).mpr (hp t ht)
    have hpx := Metric.mem_cthickening_of_dist_le (p.eval (X t)) (Y t) r _ hy
      ((le_of_lt hd).trans (min_le_left _ _))
    have hyx := Metric.mem_cthickening_of_dist_le (Y t) (Y t) r _ hy (by simpa using hr.le)
    have hu' := hu _ hpx _ hyx (hd.trans_le (min_le_right _ _))
    have hc := (vec_dist_lt (by positivity : 0 < ε/2)).mp hu' k
    rw [Net.eval_thenNet,show q.eval (p.eval (X t)) k - Z t k =
          (q.eval (p.eval (X t)) k - q.eval (Y t) k) + (q.eval (Y t) k - Z t k) by ring]
    exact (abs_add_le _ _).trans_lt (by linarith [hq t ht k])

theorem ApproxOn.tracks {T : Type*} {i o w d : ℕ} {α : ℝ} {I : Set T}
    {X : T → V i} {F : V i → V o} (h : ApproxOn α w d (X '' I) F) :
    Tracks α w d I X (F ∘ X) := by
  intro ε hε
  obtain ⟨p,hw,hd,hp⟩ := h ε hε
  exact ⟨p,hw,hd,fun t ht => hp _ ⟨t,ht,rfl⟩⟩

theorem ApproxOn.comp_image {i j o w d e : ℕ} {α : ℝ} {K : Set (V i)}
    {F : V i → V j} {G : V j → V o} (hK : IsCompact K) (hF : ContinuousOn F K)
    (hp : ApproxOn α w d K F) (hq : ApproxOn α w e (F '' K) G) :
    ApproxOn α w (d+e) K (G ∘ F) :=
  Tracks.comp (hK.image_of_continuousOn hF) (show Tracks α w d K id F from hp) hq.tracks

theorem Tracks.affine {T : Type*} {i o w : ℕ} {α : ℝ} {I : Set T}
    (X : T → V i) (A : Aff i o) : Tracks α w 0 I X (A ∘ X) :=
  (ApproxOn.affine A).tracks

theorem Tracks.mono_depth {T : Type*} {i o w d e : ℕ} {α : ℝ} {I : Set T}
    {X : T → V i} {Y : T → V o} (h : Tracks α w d I X Y) (hde : d ≤ e) :
    Tracks α w e I X Y := by
  intro ε hε
  obtain ⟨n,hw,hd,he⟩ := h ε hε
  exact ⟨n,hw,hd.trans hde,he⟩

theorem Tracks.congr {T : Type*} {i o w d : ℕ} {α : ℝ} {I : Set T}
    {X X' : T → V i} {Y Y' : T → V o} (h : Tracks α w d I X Y)
    (hx : EqOn X X' I) (hy : EqOn Y Y' I) : Tracks α w d I X' Y' := by
  intro ε hε
  obtain ⟨n,hw,hd,he⟩ := h ε hε
  exact ⟨n,hw,hd,fun t ht => by simpa only [←hx ht,←hy ht] using he t ht⟩

theorem Tracks.limit {T : Type*} {i o w d : ℕ} {α : ℝ} {I : Set T}
    {X : T → V i} {Y : T → V o}
    (h : ∀ ε > 0, ∃ Z : T → V o, Tracks α w d I X Z ∧
      ∀ t ∈ I, ∀ j, |Z t j-Y t j|<ε) : Tracks α w d I X Y := by
  intro ε hε
  obtain ⟨Z,hZ,hclose⟩ := h (ε/2) (by positivity)
  obtain ⟨n,hw,hd,hn⟩ := hZ (ε/2) (by positivity)
  refine ⟨n,hw,hd,fun x hx j => ?_⟩
  rw [show n.eval (X x) j-Y x j=(n.eval (X x) j-Z x j)+(Z x j-Y x j) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith [hn x hx j,hclose x hx j])

end CW4
