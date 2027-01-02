import CW2.PeriodicCombCore

noncomputable section
namespace CW2

private theorem tooth_rise {c r x : ℝ} (hr : 0 < r) (h1 : c-r ≤ x) (h2 : x ≤ c) :
    tooth c r x=1+(x-c)/r := by
  unfold tooth
  rw [abs_of_nonpos (by linarith : x-c ≤ 0),max_eq_left]
  · ring
  · have h := (div_le_iff₀ hr).2 (by linarith : -(x-c) ≤ 1*r)
    linarith

private theorem tooth_fall {c r x : ℝ} (hr : 0 < r) (h1 : c ≤ x) (h2 : x ≤ c+r) :
    tooth c r x=1-(x-c)/r := by
  unfold tooth
  rw [abs_of_nonneg (by linarith : 0 ≤ x-c),max_eq_left]
  have h := (div_le_iff₀ hr).2 (by linarith : x-c ≤ 1*r)
  linarith

/-- The sum of the two unshrunk mean corrections is one wider tooth.
The factor two is intentional (heights 0,1,2,1,0 at the five vertices). -/
theorem tooth_triple {a : ℝ} (ha : 0 < a) (x : ℝ) :
    tooth a a x+2*tooth (2*a) a x+tooth (3*a) a x=2*tooth (2*a) (2*a) x := by
  by_cases h0 : x ≤ 0
  · rw [tooth_left ha (by linarith : x ≤ a-a),tooth_left ha (by linarith : x ≤ 2*a-a),
      tooth_left ha (by linarith : x ≤ 3*a-a),tooth_left (by positivity : 0 < 2*a) (by linarith : x ≤ 2*a-2*a)]
    ring
  by_cases h1 : x ≤ a
  · rw [tooth_rise ha (by linarith : a-a ≤ x) h1,tooth_left ha (by linarith : x ≤ 2*a-a),
      tooth_left ha (by linarith : x ≤ 3*a-a),tooth_rise (by positivity : 0 < 2*a) (by linarith : 2*a-2*a ≤ x) (by linarith : x ≤ 2*a)]
    field_simp; ring
  by_cases h2 : x ≤ 2*a
  · rw [tooth_fall ha (by linarith : a ≤ x) (by linarith : x ≤ a+a),
      tooth_rise ha (by linarith : 2*a-a ≤ x) h2,tooth_left ha (by linarith : x ≤ 3*a-a),
      tooth_rise (by positivity : 0 < 2*a) (by linarith : 2*a-2*a ≤ x) h2]
    field_simp; ring
  by_cases h3 : x ≤ 3*a
  · rw [tooth_right ha (by linarith : a+a ≤ x),tooth_fall ha (by linarith : 2*a ≤ x) (by linarith : x ≤ 2*a+a),
      tooth_rise ha (by linarith : 3*a-a ≤ x) h3,
      tooth_fall (by positivity : 0 < 2*a) (by linarith : 2*a ≤ x) (by linarith : x ≤ 2*a+2*a)]
    field_simp; ring
  by_cases h4 : x ≤ 4*a
  · rw [tooth_right ha (by linarith : a+a ≤ x),tooth_right ha (by linarith : 2*a+a ≤ x),
      tooth_fall ha (by linarith : 3*a ≤ x) (by linarith : x ≤ 3*a+a),
      tooth_fall (by positivity : 0 < 2*a) (by linarith : 2*a ≤ x) (by linarith : x ≤ 2*a+2*a)]
    field_simp; ring
  · rw [tooth_right ha (by linarith : a+a ≤ x),tooth_right ha (by linarith : 2*a+a ≤ x),
      tooth_right ha (by linarith : 3*a+a ≤ x),tooth_right (by positivity : 0 < 2*a) (by linarith : 2*a+2*a ≤ x)]
    ring

private theorem tooth_shift (c r p d : ℝ) : tooth c r (p+d)=tooth (c-d) r p := by
  unfold tooth
  rw [show p+d-c=p-(c-d) by ring]

private theorem tooth_translate (e c r p : ℝ) : tooth c r (p-e)=tooth (e+c) r p := by
  unfold tooth
  rw [show p-e-c=p-(e+c) by ring]

def signedMeanSum (a γ : ℝ) (m : ℕ) (p : ℝ) : ℝ :=
  (altTeeth a (3*a/2) (a-γ) m).run (p+a/2) +
  (altTeeth a (3*a/2) (a-γ) m).run (p-a/2) +
  (altTeeth a (5*a/2) (a-γ) m).run (p+a/2) +
  (altTeeth a (5*a/2) (a-γ) m).run (p-a/2)

theorem signedMeanSum_on_block {a γ p : ℝ} (hg : 0 < γ) (hga : γ < a)
    (m j : ℕ) (hj : j < m) (hp : edge a j ≤ p) (hp' : p ≤ edge a (j+1)) :
    signedMeanSum a γ m p = altSign j*(tooth (edge a j+a) (a-γ) p +
      2*tooth (edge a j+2*a) (a-γ) p + tooth (edge a j+3*a) (a-γ) p) := by
  have h₁ := altTeeth_on_block (off:=3*a/2) (v:=a/2) m j hj hg hga (by linarith) (by linarith) hp hp'
    (by rw [abs_of_pos (by linarith : 0 < a/2)]; linarith)
  have h₂ := altTeeth_on_block (off:=3*a/2) (v:= -(a/2)) m j hj hg hga (by linarith) (by linarith) hp hp'
    (by rw [abs_neg,abs_of_pos (by linarith : 0 < a/2)]; linarith)
  have h₃ := altTeeth_on_block (off:=5*a/2) (v:=a/2) m j hj hg hga (by linarith) (by linarith) hp hp'
    (by rw [abs_of_pos (by linarith : 0 < a/2)]; linarith)
  have h₄ := altTeeth_on_block (off:=5*a/2) (v:= -(a/2)) m j hj hg hga (by linarith) (by linarith) hp hp'
    (by rw [abs_neg,abs_of_pos (by linarith : 0 < a/2)]; linarith)
  rw [signedMeanSum,sub_eq_add_neg p (a/2),h₁,h₂,h₃,h₄]
  simp only [tooth_shift,altOff]
  by_cases h : j%2=0
  · simp only [if_pos h]
    rw [show edge a j+3*a/2-a/2=edge a j+a by ring,
      show edge a j+3*a/2- -(a/2)=edge a j+2*a by ring,
      show edge a j+5*a/2-a/2=edge a j+2*a by ring,
      show edge a j+5*a/2- -(a/2)=edge a j+3*a by ring]
    ring
  · simp only [if_neg h]
    rw [show edge a j+(4*a-3*a/2)-a/2=edge a j+2*a by ring,
      show edge a j+(4*a-3*a/2)- -(a/2)=edge a j+3*a by ring,
      show edge a j+(4*a-5*a/2)-a/2=edge a j+a by ring,
      show edge a j+(4*a-5*a/2)- -(a/2)=edge a j+2*a by ring]
    ring

/-- Replace the four shrunken shifted hats by the wider signed tooth. The
resulting uniform error vanishes with the guard shrinkage. -/
theorem signedMeanSum_wide_error {a γ p : ℝ} (hg : 0 < γ) (hga : γ < a)
    (m j : ℕ) (hj : j < m) (hp : edge a j ≤ p) (hp' : p ≤ edge a (j+1)) :
    |signedMeanSum a γ m p-2*(altTeeth a (2*a) (2*a-γ) m).run p| ≤ 5*γ/a := by
  have ha : 0 < a := lt_trans hg hga
  rw [signedMeanSum_on_block hg hga m j hj hp hp',
    altTeeth_on_unshifted ha (by linarith : 0 < 2*a-γ) (by linarith : 2*a-γ ≤ 2*a)
      (by linarith : 2*a+(2*a-γ) ≤ 4*a) m j hj hp hp']
  have hOff : altOff a (2*a) j=2*a := by unfold altOff; split_ifs <;> ring
  rw [hOff]
  let c1 := edge a j+a
  let c2 := edge a j+2*a
  let c3 := edge a j+3*a
  have htr := tooth_triple ha (p-edge a j)
  rw [tooth_translate,tooth_translate,tooth_translate,tooth_translate] at htr
  have htr' : tooth c1 a p+2*tooth c2 a p+tooth c3 a p=2*tooth c2 (2*a) p := htr
  let d1 := tooth c1 (a-γ) p-tooth c1 a p
  let d2 := tooth c2 (a-γ) p-tooth c2 a p
  let d3 := tooth c3 (a-γ) p-tooth c3 a p
  let d4 := tooth c2 (2*a-γ) p-tooth c2 (2*a) p
  have he : altSign j*(tooth (edge a j+a) (a-γ) p + 2*tooth (edge a j+2*a) (a-γ) p +
      tooth (edge a j+3*a) (a-γ) p)-2*(altSign j*tooth (edge a j+2*a) (2*a-γ) p)=
      altSign j*(d1+2*d2+d3-2*d4) := by
    dsimp [d1,d2,d3,d4,c1,c2,c3] at *
    linear_combination altSign j*htr'
  rw [he,abs_mul,altSign_abs,one_mul]
  have h1 : |d1| ≤ γ/a := tooth_shrink hg hga c1 p
  have h2 : |d2| ≤ γ/a := tooth_shrink hg hga c2 p
  have h3 : |d3| ≤ γ/a := tooth_shrink hg hga c3 p
  have h4 : |d4| ≤ γ/(2*a) := tooth_shrink hg (by linarith : γ < 2*a) c2 p
  have hs : |d1+2*d2+d3-2*d4| ≤ |d1|+2*|d2|+|d3|+2*|d4| := by
    have hA := abs_add_le d1 (2*d2)
    have hB := abs_add_le (d1+2*d2) d3
    have hC := abs_add_le (d1+2*d2+d3) (-(2*d4))
    rw [←sub_eq_add_neg,abs_neg,abs_mul] at hC
    rw [abs_mul] at hA
    norm_num at hA hC
    linarith
  have hv : 2*|d4| ≤ γ/a := by
    calc
      _ ≤ 2*(γ/(2*a)) := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ = _ := by field_simp <;> ring
  apply hs.trans
  rw [show 5*γ/a=5*(γ/a) by ring]
  linarith only [h1,h2,h3,hv]

theorem signedMeanSum_outer {a γ p : ℝ} (hg : 0 < γ) (hga : γ < a)
    (m : ℕ) (hp : p ≤ γ/2 ∨ edge a m-γ/2 ≤ p) : signedMeanSum a γ m p=0 := by
  have hv : |a/2| ≤ a/2+γ/4 := by rw [abs_of_pos (by linarith : 0 < a/2)]; linarith
  have hv' : |-(a/2)| ≤ a/2+γ/4 := by rw [abs_neg]; exact hv
  rw [signedMeanSum,sub_eq_add_neg p (a/2),
    altTeeth_outer_guard m hg hga (by linarith : 3*a/2 ≤ 3*a/2) (by linarith : 3*a/2 ≤ 5*a/2) hp hv,
    altTeeth_outer_guard m hg hga (by linarith : 3*a/2 ≤ 3*a/2) (by linarith : 3*a/2 ≤ 5*a/2) hp hv',
    altTeeth_outer_guard m hg hga (by linarith : 3*a/2 ≤ 5*a/2) (by linarith : 5*a/2 ≤ 5*a/2) hp hv,
    altTeeth_outer_guard m hg hga (by linarith : 3*a/2 ≤ 5*a/2) (by linarith : 5*a/2 ≤ 5*a/2) hp hv']
  ring

theorem wideTeeth_outer {a γ p : ℝ} (hg : 0 < γ) (hga : γ < a)
    (m : ℕ) (hp : p ≤ γ/2 ∨ edge a m-γ/2 ≤ p) :
    (altTeeth a (2*a) (2*a-γ) m).run p=0 := by
  have ha : 0 < a := lt_trans hg hga
  apply altTeeth_zero_of_all (by linarith : 0 < 2*a-γ)
  intro i hi
  have hOff : altOff a (2*a) i=2*a := by unfold altOff; split_ifs <;> ring
  rw [hOff]
  rcases hp with hp|hp
  · have he : 0 ≤ edge a i := by unfold edge; positivity
    apply tooth_left (by linarith); linarith
  · have he := edge_mono ha.le (show i+1 ≤ m by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith); linarith

end CW2
