import CW3.Unfold
import CW3.Compiler
import CW3.DecoderRows

/-! Exact width-three, two-layer implementation at each boundary. -/
noncomputable section
namespace CW3.Unfold
open CW4 CW3.DecNet

def pairOf (x : CW4.V 2) : ℝ × ℝ := (x 0, x 1)
def vecOf (S : ℝ × ℝ) : CW4.V 2 := vec2 S.1 S.2

/-- Both linear controls in the first layer keep their signs; only the
marked gates are rectified. Unmarked passthroughs are shifted on compacta. -/
def U1 (G b i : ℝ) : Aff 2 3 := r2 ![2*G,-2*G,0] ![1,1,-1]
  ![-2*G*b-i,2*G*b-i,i]
def U2 : Aff 3 3 := r3 ![1,1,-1] ![-1,-1,1] ![0,-1,-1] ![0,0,0]
def U3 (G b i : ℝ) : Aff 3 2 :=
  r3 ![2/(2*G),1] ![-1/(2*G),-1] ![1/(2*G),1] ![b,i]

theorem comp_step (G b i : ℝ) : Compiles 2
    (fun x : CW4.V 2 => vecOf (step G b i (pairOf x))) := by
  let f1 := maskMap (U1 G b i) ![true,true,false]
  let f2 := maskMap U2 ![false,true,true]
  have hh := ((Compiles.mask (U1 G b i) ![true,true,false]).seq
    (Compiles.mask U2 ![false,true,true])).seq (Compiles.affine (U3 G b i))
  apply hh.congr
  funext x j
  let s := G*(x 0-b)
  let d := i-x 1
  let v := V s d
  have hh₁ : f1 x = CW3.vec3 (max (2*s-d) 0) (max (-2*s-d) 0) d := by
    funext k; fin_cases k <;> simp [f1,maskMap,U1,r2,CW3.vec3,s,d] <;> ring_nf
  have hh₂ : f2 (f1 x) = CW3.vec3 v (max (v-d) 0) (max (-v-d) 0) := by
    rw [hh₁]; funext k; fin_cases k <;>
      simp [f2,maskMap,U2,r3,CW3.vec3,s,d,v,V] <;> ring_nf
  change U3 G b i (f2 (f1 x)) j = _
  rw [hh₂]
  fin_cases j <;>
    simp [U3,r3,vecOf,pairOf,CW4.vec2,step,K,v,s,d,CW3.vec3] <;> ring

theorem comp_run (G : ℝ) (b : ℕ → ℝ) (N : ℕ) :
    Compiles (2*N) (fun x : CW4.V 2 => vecOf (run G b (pairOf x) N)) := by
  induction N with
  | zero =>
    convert Compiles.affine (AffineMap.id ℝ (CW4.V 2)) using 1
    funext x j; fin_cases j <;> rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    apply (ih.seq (comp_step G (b (k+1)) ((k:ℝ)+1))).congr
    rfl

end CW3.Unfold
