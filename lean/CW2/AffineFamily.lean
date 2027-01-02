import CW2.BendTrace
import CW2.CenteredTransfer

noncomputable section
namespace CW2.Matched

/-- Continuity of all six explicit coefficients of a family of affine maps. -/
structure ContAffine (A : ℝ→Affine) : Prop where
  a : ContinuousAt (fun ε => (A ε).a) 0
  b : ContinuousAt (fun ε => (A ε).b) 0
  c : ContinuousAt (fun ε => (A ε).c) 0
  d : ContinuousAt (fun ε => (A ε).d) 0
  u : ContinuousAt (fun ε => (A ε).u) 0
  v : ContinuousAt (fun ε => (A ε).v) 0

theorem ContAffine.linearContinuous {A : ℝ→Affine} (h : ContAffine A) :
    Stability.LinearContinuousAt0 A := ⟨h.a,h.b,h.c,h.d⟩

theorem ContAffine.const (A : Affine) : ContAffine (fun _ => A) := by
  constructor <;> exact continuousAt_const

theorem ContAffine.after {A B : ℝ→Affine} (hA : ContAffine A) (hB : ContAffine B) :
    ContAffine (fun ε => (A ε).after (B ε)) := by
  rcases hA with ⟨ha,hb,hc,hd,hu,hv⟩
  rcases hB with ⟨ha',hb',hc',hd',hu',hv'⟩
  constructor <;> dsimp [Affine.after] <;> fun_prop

theorem ContAffine.run {A : ℝ→Affine} (hA : ContAffine A) {z : ℝ→Point}
    (hz : ContinuousAt z 0) : ContinuousAt (fun ε => (A ε).run (z ε)) 0 := by
  rcases hA with ⟨ha,hb,hc,hd,hu,hv⟩
  unfold Affine.run; fun_prop

theorem ContAffine.tangent {A : ℝ→Affine} (hA : ContAffine A) {z : ℝ→Point}
    (hz : ContinuousAt z 0) : ContinuousAt (fun ε => (A ε).linear (z ε)) 0 := by
  rcases hA with ⟨ha,hb,hc,hd,hu,hv⟩
  unfold Affine.linear; fun_prop

theorem normal_contAt (β : ℝ) {v w z : ℝ→Point} (hv : ContinuousAt v 0)
    (hw : ContinuousAt w 0) (hz : ContinuousAt z 0) (hd : det2 (v 0) (w 0)≠0) :
    ContinuousAt (fun ε => normal β (v ε) (w ε) (z ε)) 0 := by
  have hd' : (v 0).1*(w 0).2-(v 0).2*(w 0).1≠0 := hd
  unfold normal det2 pSub pScale
  dsimp
  fun_prop (discharger := exact hd')

theorem det_contAt {v w : ℝ→Point} (hv : ContinuousAt v 0) (hw : ContinuousAt w 0) :
    ContinuousAt (fun ε => det2 (v ε) (w ε)) 0 := by
  unfold det2; fun_prop

theorem det_nonzero_radius {v w : ℝ→Point} (hv : ContinuousAt v 0) (hw : ContinuousAt w 0)
    (h : det2 (v 0) (w 0)≠0) : ∃ r : ℝ, 0<r ∧ ∀ ε, |ε|<r → det2 (v ε) (w ε)≠0 := by
  obtain ⟨r,hr,hh⟩ := Metric.continuousAt_iff.mp (det_contAt hv hw) |det2 (v 0) (w 0)| (abs_pos.mpr h)
  refine ⟨r,hr,fun ε hε hzero => ?_⟩
  have he := hh (show dist ε 0 <r by simpa [Real.dist_eq] using hε)
  rw [hzero,Real.dist_eq,zero_sub,abs_neg] at he
  exact lt_irrefl _ he

theorem encode_contAt (α : ℝ) {c v w : ℝ→Point}
    (hc : ContinuousAt c 0) (hv : ContinuousAt v 0) (hw : ContinuousAt w 0)
    (hd : det2 (v 0) (w 0)≠0) : ContAffine (fun ε => encode α (c ε) (v ε) (w ε)) := by
  have hd' : (v 0).1*(w 0).2-(v 0).2*(w 0).1≠0 := hd
  constructor <;> unfold encode det2 <;> dsimp <;>
    fun_prop (discharger := exact hd')

theorem decode_contAt (α : ℝ) {c v w : ℝ→Point}
    (hc : ContinuousAt c 0) (hv : ContinuousAt v 0) (hw : ContinuousAt w 0) :
    ContAffine (fun ε => decode α (c ε) (v ε) (w ε)) := by
  constructor <;> unfold decode uncoords pAdd pScale <;> dsimp <;> fun_prop

theorem future_contAt (α : ℝ) {c v w : ℝ→Point}
    (hc : ContinuousAt c 0) (hv : ContinuousAt v 0) (hw : ContinuousAt w 0)
    (hd : det2 (v 0) (w 0)≠0) : ContAffine (fun ε => futureAffine α (c ε) (v ε) (w ε)) := by
  unfold futureAffine
  exact (decode_contAt α hc hv hw).after ((ContAffine.const _).after (encode_contAt α hc hv hw hd))

theorem corner_family_contAt (α : ℝ) {c v w z : ℝ→Point}
    (hc : ContinuousAt c 0) (hv : ContinuousAt v 0) (hw : ContinuousAt w 0)
    (hz : ContinuousAt z 0) (hd : det2 (v 0) (w 0)≠0) :
    ContinuousAt (fun ε => corner α (c ε) (v ε) (w ε) (z ε)) 0 := by
  have henc := (encode_contAt α hc hv hw hd).run hz
  have hcore : ContinuousAt (fun ε => cornerCore α ((encode α (c ε) (v ε) (w ε)).run (z ε))) 0 := by
    have hcc : Continuous (cornerCore α) := by unfold cornerCore rho; fun_prop
    exact hcc.continuousAt.comp henc
  have hdec := (decode_contAt α hc hv hw).run hcore
  simpa [decode_eval,encode_eval,corner] using hdec

theorem initialShear_contAt (s b : ℝ) : ContAffine (fun ε => (⟨1,0,-ε*s,1,0,-ε*b⟩:Affine)) := by
  constructor <;> dsimp <;> fun_prop

def initialAlt (A : Affine) (s b ε : ℝ) : Affine := A.after ⟨1,0,-ε*s,1,0,-ε*b⟩

theorem initialAlt_cont (A : Affine) (s b : ℝ) : ContAffine (initialAlt A s b) :=
  (ContAffine.const A).after (initialShear_contAt s b)

@[simp] theorem initialAlt_zero (A : Affine) (s b : ℝ) : initialAlt A s b 0=A := by
  cases A <;> simp [initialAlt,Affine.after]

theorem initialAlt_det (A : Affine) (s b ε : ℝ) : (initialAlt A s b ε).det=A.det := by
  rw [initialAlt,Affine.det_after]
  simp [Affine.det]

end CW2.Matched
