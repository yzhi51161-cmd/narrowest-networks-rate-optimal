import CW3.Compiler
import CW3.DecoderLogic

noncomputable section
namespace CW3.DecNet
open CW4

theorem pass_hinge {i : ℕ} (A : Aff i 3) : Compiles 1 (P A) := by
  apply (Compiles.mask A ![false,false,true]).congr
  funext x j
  fin_cases j <;> rfl

/-- Plain traversal, retaining the first register. All bounds hold on
arbitrary compact input sets, so signed intermediate registers are allowed. -/
theorem compiles_plain (k : ℕ) : Compiles k
    (fun x : V 2 => vec2 (x 0) ((CW4.tent^[k]) (x 1))) := by
  have one : Compiles 1 (fun x : V 2 => vec2 (x 0) (CW4.tent (x 1))) := by
    apply ((pass_hinge S1).seq (Compiles.affine R1)).congr
    exact funext plain_run
  induction k with
  | zero =>
    apply (Compiles.affine (AffineMap.id ℝ (V 2))).congr
    funext x j; fin_cases j <;> rfl
  | succ k ih =>
    have h := one.seq ih
    rw [Nat.add_comm] at h
    apply h.congr
    funext x
    simp [Function.comp_def,Function.iterate_succ_apply,vec2]

theorem compiles_step (d : ℕ) (c : ℝ) (op : DM.BitOp) :
    Compiles 3 (fun x : V 2 => vec2 (x 0) (DM.step d c (x 0) op (x 1))) := by
  have h := (((pass_hinge S1).seq (pass_hinge (S2 op.v (16*2^d)))).seq
    (pass_hinge (S3 op.v))).seq (Compiles.affine (R3 op.v ((1/(6*2^d))*op.κ*c)))
  exact h.congr (funext (perturbed_run d c op))

/-- Exact adjacent-layer implementation of the perturbed scan, including on
transition strips without a prescribed branch pattern. -/
theorem compiles_scan (c : ℝ) (ops : List DM.BitOp) :
    Compiles (3*ops.length) (fun x : V 2 => vec2 (x 0) (DM.scan c (x 0) ops (x 1))) := by
  induction ops with
  | nil =>
    apply (Compiles.affine (AffineMap.id ℝ (V 2))).congr
    funext x j; fin_cases j <;> rfl
  | cons op ops ih =>
    have h := (compiles_step ops.length c op).seq ih
    rw [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    apply h.congr
    funext x
    rfl

/-- Fold the phase while preserving the score. -/
theorem compiles_psi : Compiles 4 (fun x : V 2 => vec2 (x 0) (psi (x 1))) := by
  have h := ((((pass_hinge psiStart).seq (pass_hinge (psiMid (-1) (1/2)))).seq
    (pass_hinge (psiMid 2 1))).seq (pass_hinge (psiMid (-2) (1/2)))).seq (Compiles.affine psiEnd)
  exact h.congr (funext psi_run)

end CW3.DecNet
