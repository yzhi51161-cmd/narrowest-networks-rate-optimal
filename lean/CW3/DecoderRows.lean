import CW4.Basic
import CW4.FoldUniform

noncomputable section
namespace CW3.DecNet
open CW4
/-- Two and three column affine maps; the output dimension is arbitrary. -/
def r2 {o : ℕ} (a b k : V o) : Aff 2 o where
  toFun x := fun i => a i*x 0+b i*x 1+k i
  linear := {
    toFun := fun x i => a i*x 0+b i*x 1
    map_add' := by intro x y; funext i; simp; ring
    map_smul' := by intro s x; funext i; simp; ring }
  map_vadd' := by intro x y; funext i; simp; ring

def r3 {o : ℕ} (a b c k : V o) : Aff 3 o where
  toFun x := fun i => a i*x 0+b i*x 1+c i*x 2+k i
  linear := {
    toFun := fun x i => a i*x 0+b i*x 1+c i*x 2
    map_add' := by intro x y; funext i; simp; ring
    map_smul' := by intro s x; funext i; simp; ring }
  map_vadd' := by intro x y; funext i; simp; ring

theorem tentH (z : ℝ) : CW4.tent z = 2*z-4*max (z-1/2) 0 := by
  unfold CW4.tent
  split_ifs with h
  · rw [max_eq_right (by linarith : z-1/2 ≤ 0)]; ring
  · rw [max_eq_left (by linarith : 0 ≤ z-1/2)]; ring

/-- Three nested affine/ReLU gates realize the ternary minimum, for unrestricted
real arguments. In particular the identity is valid on the bad strips. -/
theorem min_gate (a b c : ℝ) :
  b-max (b-a+max (a-c) 0) 0 = min (min a b) c := by
  rcases le_total a c with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    simp only [add_zero]
    by_cases hab : a ≤ b
    · rw [min_eq_left hab,min_eq_left h,max_eq_left (sub_nonneg.mpr hab)]; ring
    · have hba := le_of_not_ge hab
      rw [min_eq_right hba,min_eq_left (hba.trans h),max_eq_right (sub_nonpos.mpr hba)]; ring
  · rw [max_eq_left (sub_nonneg.mpr h), show b-a+(a-c)=b-c by ring]
    by_cases hcb : c ≤ b
    · rw [max_eq_left (sub_nonneg.mpr hcb),min_eq_right (le_min h hcb)]; ring
    · have hbc := le_of_not_ge hcb
      rw [max_eq_right (sub_nonpos.mpr hbc),min_eq_right (hbc.trans h),min_eq_left hbc]; ring

/-- Four-knot phase mask. Its expression is also the implementation contract. -/
def psi (p : ℝ) : ℝ :=
  1/2 - max (p+1/2) 0 + 2*max p 0 - 2*max (p-1) 0 + max (p-3/2) 0

theorem psi_spec (p : ℝ) :
  psi p = if p ≤ -1/2 then 1/2 else if p ≤ 0 then -p else
    if p ≤ 1 then p else if p ≤ 3/2 then 2-p else 1/2 := by
  unfold psi
  split_ifs with h0 h1 h2 h3
  · rw [max_eq_right (by linarith : p+1/2 ≤ 0), max_eq_right (by linarith : p ≤ 0),
        max_eq_right (by linarith : p-1 ≤ 0),max_eq_right (by linarith : p-3/2 ≤ 0)]; ring
  · rw [max_eq_left (by linarith : 0 ≤ p+1/2),max_eq_right h1,
        max_eq_right (by linarith : p-1 ≤ 0),max_eq_right (by linarith : p-3/2 ≤ 0)]; ring
  · rw [max_eq_left (by linarith : 0 ≤ p+1/2),max_eq_left (by linarith : 0 ≤ p),
        max_eq_right (by linarith : p-1 ≤ 0),max_eq_right (by linarith : p-3/2 ≤ 0)]; ring
  · rw [max_eq_left (by linarith : 0 ≤ p+1/2),max_eq_left (by linarith : 0 ≤ p),
        max_eq_left (by linarith : 0 ≤ p-1),max_eq_right (by linarith : p-3/2 ≤ 0)]; ring
  · rw [max_eq_left (by linarith : 0 ≤ p+1/2),max_eq_left (by linarith : 0 ≤ p),
        max_eq_left (by linarith : 0 ≤ p-1),max_eq_left (by linarith : 0 ≤ p-3/2)]; ring

end CW3.DecNet
