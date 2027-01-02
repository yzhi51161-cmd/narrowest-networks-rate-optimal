import CW4.Hinge
import CW4.FoldUniform
import CW4.Composition
import CW2.FastReadout
import CW2.OneLayerNet
import CW2.Codebook

/-! One periodic fold is transported through the already verified one-layer
crossed-wedge reader. A variable vertical translation needs two layers total
for the forward and inverse lifts. The uniform estimate includes the cusp. -/
noncomputable section
namespace CW4
open Set
open CW2 (Point)
namespace FastFold
open CW2.Readout (Digit)

def digit : Digit := CW2.Readout.fixed false
@[simp] theorem digit_base : digit.base = 8 := rfl

def fold (α θ : ℝ) (z : V 2) : V 2 :=
  let w := CW2.FastReadout.step α θ digit (z 0-1/2,z 1)
  vec2 (w.1/4-1) (w.2+1/2)

def unfoldFold (α θ : ℝ) (z : V 2) : V 2 :=
  let w := CW2.FastReadout.back α θ digit (4*(z 0+1),z 1-1/2)
  vec2 (w.1+1/2) w.2

private theorem eq2 {u v : V 2} (h0 : u 0=v 0) (h1 : u 1=v 1) : u=v := by
  funext i; fin_cases i
  · exact h0
  · exact h1

private theorem ga_oneLayer (α : ℝ) (A B : Aff 2 2) :
    GlobalApprox α 2 1 (fun z => B (act α (A z))) := by
  have hact : Continuous (act α (n:=2)) := by
    apply continuous_pi
    intro j
    simp only [act,rho]
    fun_prop
  refine ⟨B.continuous_of_finiteDimensional.comp (hact.comp A.continuous_of_finiteDimensional),
    fun K hK ε hε => ?_⟩
  exact ⟨Net.layer A (Net.out B),by simp [ExactWidth,Net.widths],by rfl,
    fun z hz i => by simpa only [Net.eval,sub_self,abs_zero] using hε⟩

/-- The affine conjugate of the CW2 lift is an exact single hidden layer. -/
theorem ga_fold (α θ : ℝ) : GlobalApprox α 2 1 (fold α θ) := by
  let A := aff2 1 0 (-1/2) (-1) (θ*(1-α)) (1/2)
  let B := aff2 (-2/(1-α)) (-2/(1-α)) 1 (1/(1+α)) (-1/(1+α)) (1/2)
  have h : fold α θ = fun z => B (act α (A z)) := by
    funext z
    have h0 : A z 0=z 0-1/2 := by simp [A] <;> ring
    have h1 : A z 1= -(z 0-1/2)+θ*(1-α)*z 1 := by simp [A] <;> ring
    apply eq2 <;>
      simp only [fold,CW2.FastReadout.step,digit_base,vec2_zero,vec2_one,B,aff2_zero,aff2_one,act,h0,h1,
        CW2.rho,rho] <;> ring
  rw [h]
  exact ga_oneLayer α A B

private theorem invAct_via {α : ℝ} (ha : 0 < α) (hb : α < 1) (x : ℝ) :
    CW2.FastReadout.invAct α x = -rho α (-x)/α :=
  CW2.invRho_via_rho ha hb x

/-- The inverse is also a single layer, with the same fixed activation. -/
theorem ga_unfold {α : ℝ} (ha : 0 < α) (hb : α < 1) (θ : ℝ) (hθ : θ≠0) :
    GlobalApprox α 2 1 (unfoldFold α θ) := by
  let A := aff2 ((1-α)/4) (-(1+α)/2) (α/2) ((1-α)/4) ((1+α)/2) (-1/2)
  let B := aff2 (-1/α) 0 (1/2) (-1/(α*(θ*(1-α)))) (-1/(α*(θ*(1-α)))) 0
  have h : unfoldFold α θ = fun z => B (act α (A z)) := by
    funext z
    have h0 : A z 0= -CW2.FastReadout.rawR α digit (4*(z 0+1),z 1-1/2) := by
      simp only [A,aff2_zero,CW2.FastReadout.rawR,digit_base]; ring
    have h1 : A z 1= -CW2.FastReadout.rawS α digit (4*(z 0+1),z 1-1/2) := by
      simp only [A,aff2_one,CW2.FastReadout.rawS,digit_base]; ring
    apply eq2 <;>
      simp only [unfoldFold,CW2.FastReadout.back,vec2_zero,vec2_one,B,aff2_zero,aff2_one,act,h0,h1,
        invAct_via ha hb] <;>
      field_simp [ha.ne',hθ,show 1-α≠0 by linarith] <;> ring
  rw [h]
  exact ga_oneLayer α A B

def replay (α θ : ℝ) (g : ℝ→ℝ) (z : V 2) : V 2 :=
  unfoldFold α θ (planeShear (fun t => (θ*CW2.FastReadout.ξ α)*g t) (fold α θ z))

def sampled (α θ : ℝ) (g : ℝ→ℝ) (x y : ℝ) : ℝ :=
  g ((CW2.FastReadout.step α θ digit (x-1/2,y)).1/4-1)

def displacement (α θ : ℝ) (g : ℝ→ℝ) (x y : ℝ) : Point :=
  CW2.FastReadout.pull α θ 1 digit (x-1/2,y) (0,sampled α θ g x y)

theorem replay_eq {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ)
    (g : ℝ→ℝ) (x y : ℝ) :
    replay α θ g (vec2 x y) =
      vec2 (x+(displacement α θ g x y).1) (y+(displacement α θ g x y).2) := by
  let z : Point := (x-1/2,y)
  let w := CW2.FastReadout.step α θ digit z
  let a := sampled α θ g x y
  let b := displacement α θ g x y
  have h : CW2.Readout.delta z b 1 =
      CW2.FastReadout.back α θ digit (CW2.Readout.delta w (0,a) (1*θ*CW2.FastReadout.ξ α)) :=
    CW2.FastReadout.pull_spec ha hb hθ zero_lt_one digit z (0,a)
  have ht : CW2.FastReadout.back α θ digit (w.1,w.2+θ*CW2.FastReadout.ξ α*a) =
      (z.1+b.1,z.2+b.2) := by simpa [CW2.Readout.delta] using h.symm
  change vec2 ((CW2.FastReadout.back α θ digit (4*((w.1/4-1)+1),w.2+1/2+(θ*CW2.FastReadout.ξ α)*a-1/2)).1+1/2)
       (CW2.FastReadout.back α θ digit (4*((w.1/4-1)+1),w.2+1/2+(θ*CW2.FastReadout.ξ α)*a-1/2)).2 =
    vec2 (x+b.1) (y+b.2)
  rw [show 4*(w.1/4-1+1)=w.1 by ring,
      show w.2+1/2+θ*CW2.FastReadout.ξ α*a-1/2=w.2+θ*CW2.FastReadout.ξ α*a by ring,ht]
  apply eq2 <;> simp only [vec2_zero,vec2_one,z] <;> ring

private theorem tent_center (x : ℝ) :
    CW2.Readout.tent digit (x-1/2)/4-1=tent x := by
  unfold CW2.Readout.tent tent
  rw [digit_base]
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]; ring

private theorem tent_peak (x : ℝ) : |tent x-1|=2*|x-1/2| := by
  rw [←tent_center]
  unfold CW2.Readout.tent
  rw [digit_base,show (8*(1-|x-1/2|))/4-1-1= -(2*|x-1/2|) by ring,
    abs_neg,abs_of_nonneg (by positivity)]

/-- A uniform one-step estimate for the periodic fold, including points whose
two activation lines have the same sign or which cross a fold during replay. -/
theorem replay_bound (g : ℝ → ℝ) {α θ K M B x y : ℝ}
    (ha : 0 < α) (hb : α < 1) (hθ : 0 < θ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hm : ∀ a, |g a| ≤ M) (hl : ∀ a b, |g a-g b| ≤ K*|a-b|)
    (hzero : g 1=0) (hy : |y| ≤ B) :
    |replay α θ g (vec2 x y) 0-x| ≤ θ*M ∧
    |replay α θ g (vec2 x y) 1-(y+orient g x)| ≤ K*θ*(6*B+4*M) := by
  let z : Point := (x-1/2,y)
  let w := CW2.FastReadout.step α θ digit z
  let a := sampled α θ g x y
  let b := displacement α θ g x y
  have ham : |a| ≤ M := hm _
  have hw : |w.1/4-1-tent x| ≤ 2*θ*B := by
    have h := (CW2.FastReadout.step_close ha hb hθ digit z).1
    rw [digit_base] at h
    change |w.1-CW2.Readout.tent digit (x-1/2)| ≤ 8*θ*|y| at h
    rw [←tent_center,show w.1/4-1-(CW2.Readout.tent digit (x-1/2)/4-1)=
      (w.1-CW2.Readout.tent digit (x-1/2))/4 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num : (0:ℝ)<4)]
    have h' := mul_le_mul_of_nonneg_left hy hθ.le
    linarith only [h,h']
  have haerr : |a-g (tent x)| ≤ 2*K*θ*B := by
    exact (hl _ _).trans ((mul_le_mul_of_nonneg_left hw hK).trans_eq (by ring))
  have hp (q : ℝ) : |orient g q|=|g (tent q)| := by
    unfold orient; split_ifs <;> simp
  obtain ⟨hbx,hby⟩ := CW2.FastReadout.pull_bound ha hb hθ zero_lt_one digit z (0,a)
  change |b.1| ≤ θ*(|a|+|0|) at hbx
  change |b.2| ≤ |a|+|0| at hby
  simp only [abs_zero,add_zero] at hbx hby
  rw [replay_eq ha hb hθ]
  simp only [vec2_zero,vec2_one,add_sub_cancel_left,add_sub_add_left_eq_sub]
  change |b.1| ≤ θ*M ∧ |b.2-orient g x| ≤ K*θ*(6*B+4*M)
  refine ⟨hbx.trans (mul_le_mul_of_nonneg_left ham hθ.le),?_⟩
  by_cases hnear : |x-1/2| ≤ θ*(B+M)
  · have ht := hl (tent x) 1
    rw [hzero,sub_zero,tent_peak] at ht
    have ht' : |g (tent x)| ≤ 2*K*θ*(B+M) := by
      calc
        _ ≤ K*(2*|x-1/2|) := ht
        _ ≤ K*(2*(θ*(B+M))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnear (by norm_num)) hK
        _ = _ := by ring
    have ha' : |a| ≤ |a-g (tent x)|+|g (tent x)| := by
      simpa only [sub_add_cancel] using abs_add_le (a-g (tent x)) (g (tent x))
    have htri := abs_sub b.2 (orient g x)
    rw [hp] at htri
    nlinarith only [ht',haerr,ha',hby,htri]
  · have hq : x-1/2≠0 := by
      intro h; apply hnear
      rw [h,abs_zero]; positivity
    have hpen : θ*(1-α)*|y| ≤ θ*B := by
      have hy' := mul_le_mul_of_nonneg_left hy hθ.le
      have h := mul_nonneg (mul_nonneg hθ.le ha.le) (abs_nonneg y)
      nlinarith only [h,hy']
    have hd := mul_le_mul_of_nonneg_left ham hθ.le
    have hcond : |z.1-(x-1/2)|+θ*(1-α)*|z.2|+1*θ*(|(0:ℝ)|+|a|) < |x-1/2| := by
      simp only [z,sub_self,abs_zero,zero_add,one_mul]
      linarith only [hpen,hd,lt_of_not_ge hnear]
    have h := CW2.FastReadout.pull_on ha hb hθ zero_lt_one digit z (0,a) hcond hq
    have hB2 : b.2 = CW2.Readout.branch (x-1/2)*a := by
      have h' := congrArg Prod.snd h
      simpa [b,displacement,a,z] using h'
    rw [hB2,CW2.Readout.branch,orient]
    have hbig : 2*K*θ*B ≤ K*θ*(6*B+4*M) := by
      nlinarith only [mul_nonneg (mul_nonneg hK hθ.le) hB,
        mul_nonneg (mul_nonneg hK hθ.le) hM]
    by_cases hx : x≤1/2
    · have hx' : x-1/2 < 0 := lt_of_le_of_ne (sub_nonpos.mpr hx) hq
      rw [if_pos hx',if_pos hx,one_mul]
      exact haerr.trans hbig
    · rw [if_neg (not_lt_of_ge (sub_nonneg.mpr (lt_of_not_ge hx).le)),if_neg hx,neg_one_mul,neg_sub_neg,abs_sub_comm]
      exact haerr.trans hbig

end FastFold
end CW4
