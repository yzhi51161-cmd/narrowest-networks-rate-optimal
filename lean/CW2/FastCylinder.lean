import CW2.FastReadout
import CW2.OneLayerNet
import CW2.Cylinder
import CW2.Deposition

namespace CW2.FastReadout
open CW2.Readout
noncomputable def shift (α θ lam : ℝ) (ds : List Digit) (z : Plane) : Plane :=
  backward α θ ds ((forward α θ ds z).1,(forward α θ ds z).2+travel α θ lam ds 1)
noncomputable def comb (ε : ℝ) (H : ℝ → ℝ) (z : Plane) : Plane := (z.1+ε*H z.2,z.2)
noncomputable def deposition (α θ lam ε : ℝ) (ds : List Digit) (H : ℝ → ℝ) (z : Plane) : Plane :=
  shift α θ (-lam) ds (comb ε H (shift α θ lam ds z))

theorem shift_as_delta {α θ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (lam : ℝ) (ds : List Digit) (z : Plane) :
    shift α θ lam ds z = delta z (disp α θ lam ds 1 z) 1 :=
  (disp_as_conjugate hα hα1 hθ zero_lt_one lam ds z).symm

theorem shift_cancel {α θ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (lam : ℝ) (ds : List Digit) (z : Plane) :
    shift α θ (-lam) ds (shift α θ lam ds z) = z := by
  unfold shift
  rw [forward_backward hα hα1 hθ]
  dsimp only
  have h : travel α θ (-lam) ds 1 = -travel α θ lam ds 1 := by unfold travel; ring
  rw [h,add_neg_cancel_right]
  exact backward_forward hα hα1 hθ ds z

theorem deposition_off {α θ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (lam ε : ℝ) (ds : List Digit)
    (H : ℝ → ℝ) (z : Plane) (h : H (shift α θ lam ds z).2 = 0) :
    deposition α θ lam ε ds H z = z := by
  have hh : comb ε H (shift α θ lam ds z) = shift α θ lam ds z := by simp [comb,h]
  rw [deposition,hh,shift_cancel hα hα1 hθ]

/-- An exact deposition on a common decoder cylinder; the intermediate lateral translation
must stay in it. Outside the supporting cylinders use deposition_off, including at folds. -/
theorem deposition_on {α θ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) (lam ε : ℝ) (ds : List Digit)
    (H : ℝ → ℝ) (z v : Plane)
    (hda : disp α θ lam ds 1 z = v)
    (hdb : disp α θ lam ds 1 (z.1+ε*H (z.2+v.2),z.2) = v) :
    deposition α θ lam ε ds H z = (z.1+ε*H (z.2+v.2),z.2) := by
  let w : Plane := (z.1+ε*H (z.2+v.2),z.2)
  have heq : comb ε H (shift α θ lam ds z) = shift α θ lam ds w := by
    rw [shift_as_delta hα hα1 hθ,shift_as_delta hα hα1 hθ,hda,hdb]
    dsimp only [comb,delta,w]; ext <;> ring
  rw [deposition,heq,shift_cancel hα hα1 hθ]


theorem fast_forward_eq (α θ : ℝ) (ds : List Digit) :
    forward α θ ds = fastLiftWord α (θ*(1-α)) (ds.map Digit.base) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => funext z; simp only [forward,List.map_cons,fastLiftWord,Function.comp_apply,ih] <;> rfl

theorem fast_backward_eq (α θ : ℝ) (ds : List Digit) :
    backward α θ ds = fastInvWord α (θ*(1-α)) (ds.map Digit.base) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => funext z; simp only [backward,List.map_cons,fastInvWord,Function.comp_apply,ih] <;> rfl

theorem shift_eq (α θ lam : ℝ) (ds : List Digit) :
    shift α θ lam ds = fastReader α (θ*(1-α)) (ds.map Digit.base) (travel α θ lam ds 1) := by
  funext z; simp only [shift,fastReader,Function.comp_apply,←fast_forward_eq,←fast_backward_eq,liftP]

theorem deposition_compiles {α θ : ℝ} (ha : 0 < α) (hb : α < 1)
    (lam ε : ℝ) (ds : List Digit) (H : HingeSum) :
    Compiles α (4*ds.length+2*H.knots.length) (deposition α θ lam ε ds H.run) := by
  have h := compiles_fastDeposit ha hb (θ*(1-α)) (ds.map Digit.base)
    (travel α θ lam ds 1) (H.scale ε)
  have he : travel α θ (-lam) ds 1= -travel α θ lam ds 1 := by unfold travel; ring
  have heq : deposition α θ lam ε ds H.run =
      fastDeposit α (θ*(1-α)) (ds.map Digit.base) (travel α θ lam ds 1) (H.scale ε) := by
    funext z; simp only [deposition,fastDeposit,Function.comp_apply,←he,←shift_eq,comb,shearX,HingeSum.run_scale]
  rw [heq]
  simpa using h

end CW2.FastReadout
