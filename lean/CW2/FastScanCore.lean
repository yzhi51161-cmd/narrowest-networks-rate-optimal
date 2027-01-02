import CW2.FastCylinder
import CW2.ScanCore

noncomputable section
namespace CW2.Fast

/-- One pass acts by honest shears and a reversible tent word. -/
def readPass (m h : HingeSum) (α θ lam ε : ℝ) (ds : List Readout.Digit) : Point → Point :=
  shearX (meanCorrection (h.scale ε) lam).run ∘
    marked m.run (FastReadout.deposition α θ lam ε ds h.run)

theorem compiles_readPass {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (ht : θ ≠ 0)
    (m h : HingeSum) (lam ε : ℝ) (ds : List Readout.Digit) :
    Compiles α (4*ds.length+4*m.knots.length+6*h.knots.length)
      (readPass m h α θ lam ε ds) := by
  have h1 := compiles_shearX ha hb m
  have h2 := FastReadout.deposition_compiles (θ:=θ) ha hb lam ε ds h
  have h3 := compiles_shearX ha hb (m.scale (-1))
  have h4 := compiles_shearX ha hb (meanCorrection (h.scale ε) lam)
  have hc := compiles_seq (compiles_seq (compiles_seq h1 h2) h3) h4
  have he : shearX (m.scale (-1)).run = removeMark m.run := by
    funext z
    simp [shearX,removeMark,sub_eq_add_neg]
  rw [he] at hc
  simp only [HingeSum.scale_length,meanCorrection_knots] at hc
  convert hc using 1 <;> omega

/-- At every fold inside a guard the entire marked pass is identically the
identity. This is much stronger than a first order cancellation. -/
theorem readPass_off {α θ : ℝ} (hα : 0 < α) (hα1 : α < 1) (ht : 0 < θ) (m h : HingeSum)
    (lam ε b : ℝ) (ds : List Readout.Digit) (q p : ℝ)
    (hbound : |(FastReadout.disp α θ lam ds 1 (q+m.run p,p)).2| ≤ b)
    (hlam : |lam| ≤ b)
    (hzero : ∀ v : ℝ, |v| ≤ b → h.run (p+v)=0) :
    readPass m h α θ lam ε ds (q,p) = (q,p) := by
  have hshift : h.run (FastReadout.shift α θ lam ds (q+m.run p,p)).2 = 0 := by
    rw [FastReadout.shift_as_delta hα hα1 ht]
    simp only [Readout.delta,one_mul]
    exact hzero _ hbound
  have hd := FastReadout.deposition_off hα hα1 ht lam ε ds h.run
    (q+m.run p,p) hshift
  have hm : marked m.run (FastReadout.deposition α θ lam ε ds h.run) (q,p) = (q,p) := by
    apply marked_inactive
    simpa [shearX] using hd
  simp only [readPass,Function.comp_apply,hm,shearX,meanCorrection_run,
    HingeSum.run_scale,hzero lam hlam,hzero (-lam) (by simpa using hlam)]
  simp [sub_eq_add_neg,hzero (-lam) (by simpa using hlam)]

/-- A pass with a certified local translation deposits a horizontal increment
and preserves the phase exactly; the sign estimate is used only on this cylinder. -/
theorem readPass_on {α θ : ℝ} (hα : 0 < α) (hα1 : α < 1) (ht : 0 < θ) (m h : HingeSum)
    (lam ε : ℝ) (ds : List Readout.Digit) (q p : ℝ) (v : Point)
    (ha : FastReadout.disp α θ lam ds 1 (q+m.run p,p) = v)
    (hb : FastReadout.disp α θ lam ds 1 (q+m.run p+ε*h.run (p+v.2),p) = v) :
    readPass m h α θ lam ε ds (q,p) =
      (q+ε*(h.run (p+v.2)-(h.run (p+lam)+h.run (p-lam))/2),p) := by
  have hd := FastReadout.deposition_on hα hα1 ht lam ε ds h.run (q+m.run p,p) v ha hb
  have hm : marked m.run (FastReadout.deposition α θ lam ε ds h.run) (q,p) =
      bumpX (q,p) (ε*h.run (p+v.2)) := by
    apply marked_active
    simpa [shearX,bumpX] using hd
  simp only [readPass,Function.comp_apply,hm,shearX,bumpX,meanCorrection_run,HingeSum.run_scale]
  apply Prod.ext <;> dsimp <;> ring

end CW2.Fast
