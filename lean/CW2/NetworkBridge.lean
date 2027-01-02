import CW2.Deposition
import CW2.Cylinder

noncomputable section
namespace CW2

theorem readout_forward_eq (θ : ℝ) (ds : List Readout.Digit) (z : Point) :
    Readout.forward θ ds z = henWord θ (ds.map Readout.Digit.base) z := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih => exact ih (Readout.step θ d z)

theorem readout_backward_eq (θ : ℝ) (ds : List Readout.Digit) (z : Point) :
    Readout.backward θ ds z = unhenWord θ (ds.map Readout.Digit.base) z := by
  induction ds with
  | nil => rfl
  | cons d ds ih => change Readout.back θ d (Readout.backward θ ds z) = _
                    rw [ih]; rfl

theorem readout_shift_eq (θ lam : ℝ) (ds : List Readout.Digit) (z : Point) :
    Readout.shift θ lam ds z = reader θ (ds.map Readout.Digit.base) (Readout.travel θ lam ds 1) z := by
  simp only [Readout.shift,reader,Function.comp_apply,liftP,readout_backward_eq,readout_forward_eq]

/-- Bridge from the analytic digit reader to an ordinary adjacent-layer width-two network. -/
theorem readout_deposition_compiles {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (ht : θ ≠ 0)
    (lam ε : ℝ) (ds : List Readout.Digit) (h : HingeSum) :
    Compiles α (8*ds.length+2*h.knots.length) (Readout.deposition θ lam ε ds h.run) := by
  let bs := ds.map Readout.Digit.base
  let e := Readout.travel θ lam ds 1
  have hm : Readout.travel θ (-lam) ds 1 = -e := by dsimp [e,Readout.travel]; ring
  have heq : Readout.deposition θ lam ε ds h.run = deposit θ bs e (h.scale ε) := by
    funext z
    simp only [Readout.deposition,readout_shift_eq,hm,Readout.comb,deposit,
      Function.comp_apply,shearX,HingeSum.run_scale,bs,e]
  rw [heq]; simpa [bs] using compiles_deposit ha hb ht bs e (h.scale ε)

end CW2
