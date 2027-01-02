import CW3.FrontNet
import CW3.LowTarget

noncomputable section
namespace CW3
open CW4 Set

theorem poly_unit (a : ℕ → ℝ) (L : ℕ) (s : ℝ) :
    Front.poly (fun i : ℕ => (i:ℝ)) a L s = Approx.hingeReadout a L s := by
  induction L with
  | zero => simp [Front.poly,Front.affinePiece,Front.slope,Approx.hingeReadout]; ring
  | succ L ih =>
    simp only [Front.poly,Approx.hingeReadout,ih,Front.slope,Front.pos]
    push_cast
    rw [show (L:ℝ)+1-L=1 by ring,show (L:ℝ)+1+1-(L+1)=1 by ring]
    simp only [div_one]
    ring

theorem compiles_low (f : ℝ → ℝ) (L : ℕ) :
    Compiles L (fun x : V 1 => vec1 (Approx.plain f L (x 0))) := by
  let scale : Aff 1 1 := affRows ![![((L+1:ℕ):ℝ)]] 0
  let read : Aff 2 1 := DecNet.r2 ![1] ![0] 0
  let a : ℕ → ℝ := fun i => f (Approx.atGrid (L+1) i)
  have hinc : Front.Inc (fun i : ℕ => (i:ℝ)) L := by
    intro i hi; change (i:ℝ) < ((i+1:ℕ):ℝ); push_cast; linarith
  have H := ((Compiles.affine scale).seq (Front.compiles_pair a (fun _ => 0) hinc)).seq (Compiles.affine read)
  have he : read ∘ ((fun x : V 1 => vec2 (Front.poly (fun i : ℕ => (i:ℝ)) a L (x 0)) (Front.poly (fun i : ℕ => (i:ℝ)) (fun _ => 0) L (x 0))) ∘ scale) =
      (fun x : V 1 => vec1 (Approx.plain f L (x 0))) := by
    funext x j; fin_cases j
    simp [Function.comp_def,read,DecNet.r2,scale,vec1,vec2,Approx.plain,poly_unit,a]
  simpa only [Nat.zero_add,Nat.add_zero,he] using H

end CW3
