import CW3.DecoderRows
import CW3.DecodeMath

noncomputable section
namespace CW3.DecNet
open CW4

/-- A signed-register hidden layer: the first two coordinates are passed
verbatim and the third takes its positive part. -/
def P {i : ℕ} (A : Aff i 3) (x : V i) : V 3 :=
  ![A x 0, A x 1, max (A x 2) 0]

def S1 : Aff 2 3 := r2 ![1,0,0] ![0,1,1] ![0,0,-1/2]
def R1 : Aff 3 2 := r3 ![1,0] ![0,2] ![0,-4] ![0,0]
def S2 (v C : ℝ) : Aff 3 3 := r3 ![1,0,1-v] ![0,2,0] ![0,-4,-C] 0
def S3 (v : ℝ) : Aff 3 3 := r3 ![1,0,-1] ![0,1,0] ![0,0,1] ![0,0,v]
def R3 (v k : ℝ) : Aff 3 2 := r3 ![1,-k*v] ![0,1] ![0,-k] ![0,k*v]

@[simp] theorem P0 {i} (A : Aff i 3) (x : V i) : P A x 0 = A x 0 := rfl
@[simp] theorem P1 {i} (A : Aff i 3) (x : V i) : P A x 1 = A x 1 := rfl
@[simp] theorem P2 {i} (A : Aff i 3) (x : V i) : P A x 2 = max (A x 2) 0 := rfl

theorem plain_run (x : V 2) : R1 (P S1 x) = vec2 (x 0) (CW4.tent (x 1)) := by
  funext i; fin_cases i <;> simp [R1,r3,S1,r2,vec2,tentH] <;> ring

theorem perturbed_run (d : ℕ) (c : ℝ) (o : DM.BitOp) (x : V 2) :
    R3 o.v ((1/(6*2^d))*o.κ*c)
      (P (S3 o.v) (P (S2 o.v (16*2^d)) (P S1 x))) =
      vec2 (x 0) (DM.step d c (x 0) o (x 1)) := by
  let p := x 0
  let z := x 1
  let v := o.v
  let C := 16*(2:ℝ)^d
  let k := (1/(6*(2:ℝ)^d))*o.κ*c
  let w := max (z-1/2) 0
  let u := max ((1-v)*p - C*w) 0
  have A : P S1 x = ![p,z,w] := by
    funext i; fin_cases i
    · simp [S1,r2,p]
    · simp [S1,r2,z]
    · change max (0*x 0+1*x 1+(-1/2)) 0 = max (x 1-1/2) 0
      congr 1; ring
  have B : P (S2 v C) ![p,z,w] = ![p,CW4.tent z,u] := by
    funext i; fin_cases i <;> simp [S2,r3,tentH,u,w,sub_eq_add_neg]
  have D : P (S3 v) ![p,CW4.tent z,u] =
      ![p,CW4.tent z,max (v*(1-p) - (1-v)*p+u) 0] := by
    funext i; fin_cases i <;> simp [S3,r3] <;> congr 1 <;> ring
  change R3 v k (P (S3 v) (P (S2 v C) (P S1 x))) = _
  rw [A,B,D]
  have H := min_gate ((1-v)*p) (v*(1-p)) (C*w)
  change v*(1-p)-max (v*(1-p)-(1-v)*p+u) 0 = _ at H
  funext i; fin_cases i
  · simp [R3,r3,vec2,p]
  · change -k*v*p+1*CW4.tent z+(-k)*max (v*(1-p)-(1-v)*p+u) 0+k*v =
      CW4.tent z + k * min (min ((1-v)*p) (v*(1-p))) (C*w)
    rw [← H]; ring

/-- The moving hinge keeps a signed score (coordinate 1), the first
register untouched, and never has to reload the discarded input. -/
def psiStart : Aff 2 3 := r2 ![1,0,0] ![0,0,1] ![0,1/2,1/2]
def psiMid (coef dist : ℝ) : Aff 3 3 :=
  r3 ![1,0,0] ![0,1,0] ![0,coef,1] ![0,0,-dist]
def psiEnd : Aff 3 2 := r3 ![1,0] ![0,1] ![0,1] 0

theorem shift_hinge (p a : ℝ) (h : 0 ≤ a) :
    max (max p 0 - a) 0 = max (p-a) 0 := by
  rcases le_total 0 p with hp|hp
  · rw [max_eq_left hp]
  · rw [max_eq_right hp, max_eq_right (by linarith : 0-a ≤ 0),
        max_eq_right (by linarith : p-a ≤ 0)]

theorem psi_run (x : V 2) :
    psiEnd (P (psiMid (-2) (1/2)) (P (psiMid 2 1) (P (psiMid (-1) (1/2))
      (P psiStart x)))) = vec2 (x 0) (psi (x 1)) := by
  let p := x 1
  let q := x 0
  let h0 := max (p+1/2) 0
  let h1 := max p 0
  let h2 := max (p-1) 0
  let h3 := max (p-3/2) 0
  have A : P psiStart x = ![q,1/2,h0] := by
    funext i; fin_cases i
    · change 1*x 0+0*x 1+0 = q; dsimp [q]; ring
    · change 0*x 0+0*x 1+1/2=(1:ℝ)/2; ring
    · change max (0*x 0+1*x 1+1/2) 0=max (p+1/2) 0
      dsimp [p]; congr 1; ring
  have mid (w t : ℝ) (u a b : ℝ) :
      P (psiMid w t) ![u,a,b] = ![u,a+w*b,max (b-t) 0] := by
    funext i; fin_cases i <;> simp [P,psiMid,r3,sub_eq_add_neg] <;> ring
  have h01 : max (h0-1/2) 0 = h1 := by
    dsimp [h0,h1]; rw [shift_hinge _ _ (by norm_num),add_sub_cancel_right]
  have h12 : max (h1-1) 0 = h2 := shift_hinge p 1 (by norm_num)
  have h23 : max (h2-1/2) 0 = h3 := by
    dsimp [h2,h3]; rw [shift_hinge _ _ (by norm_num), show p-1-1/2=p-3/2 by ring]
  rw [A,mid,h01,mid,h12,mid,h23]
  funext i; fin_cases i <;> simp [psiEnd,r3,vec2,q,p,psi,h0,h1,h2,h3] <;> ring

end CW3.DecNet
