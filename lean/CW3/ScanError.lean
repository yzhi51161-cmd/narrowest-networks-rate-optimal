import CW3.DecodeMath

noncomputable section
namespace CW3.DM
open Set

/-- One-sided linear bounds hold even outside the valid phase interval. -/
def cap (v p : ℝ) := if p ≤ 1/2 then (1-v)*|p| else v*|1-p|

theorem gate_any {v p C z : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C) :
    |gate v p C z| ≤ cap v p := by
  obtain ⟨hv0,hv1⟩ := hv
  have hh : 0 ≤ C*max (z-1/2) 0 := mul_nonneg hC (le_max_right _ _)
  by_cases hp0 : p < 0
  · have hA : (1-v)*p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hp0.le
    have hB : 0 ≤ v*(1-p) := mul_nonneg hv0 (by linarith)
    rw [gate,hat,cap,min_eq_left (hA.trans hB),min_eq_left (hA.trans hh),
      if_pos (show p ≤ 1/2 by linarith),abs_mul,abs_of_nonneg (sub_nonneg.mpr hv1)]
  by_cases hp1 : 1 < p
  · have hB : v*(1-p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv0 (by linarith)
    have hA : 0 ≤ (1-v)*p := mul_nonneg (by linarith) (by linarith)
    rw [gate,hat,cap,min_eq_right (hB.trans hA),min_eq_left (hB.trans hh),
      if_neg (show ¬ p ≤ 1/2 by linarith),abs_mul,abs_of_nonneg hv0]
  have hH := (hat_unit (v:=v) (p:=p) ⟨hv0,hv1⟩ ⟨by linarith,by linarith⟩).1
  rw [gate,abs_of_nonneg (le_min hH hh)]
  unfold cap hat
  split_ifs
  · rw [abs_of_nonneg (by linarith : 0 ≤ p)]
    exact (min_le_left _ _).trans (min_le_left _ _)
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-p)]
    exact (min_le_left _ _).trans (min_le_right _ _)

def capSum (p : ℝ) (ops : List BitOp) : ℝ :=
  (ops.map (fun q => |q.κ| * cap q.v p)).sum

/-- Weighted stability of the *physical* decoder against an unperturbed orbit.
Valid for all inputs; no valid-code / itinerary / differentiability premise. -/
theorem scan_stability (ops : List BitOp) (c p z w : ℝ)
    (hv : ∀ q ∈ ops, q.v ∈ Icc (0:ℝ) 1) :
    6*|scan c p ops z - CW4.tent^[ops.length] w| ≤
      6*2^ops.length*|z-w| + |c| * capSum p ops := by
  induction ops generalizing z w with
  | nil => simp [scan,capSum]
  | cons q l ih =>
    have hs := ih (step l.length c p q z) (CW4.tent w) (fun r hr => hv r (by simp [hr]))
    simp only [List.length_cons, Function.iterate_succ_apply, scan] 
    apply hs.trans
    have hpow : 0 < (2:ℝ)^l.length := by positivity
    let D : ℝ := 6*2^l.length
    have hD : 0 < D := by dsimp [D]; positivity
    have hg := gate_any (p:=p) (z:=z) (hv q (by simp)) (by positivity : 0 ≤ (16:ℝ)*2^l.length)
    let g := gate q.v p (16*2^l.length) z
    have hg' : |(1/D)*q.κ*c*g| ≤ (1/D)*|q.κ| *|c| *cap q.v p := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤1/D)]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    have Hadd := abs_add_le (CW4.tent z-CW4.tent w) ((1/D)*q.κ*c*g)
    have hstep : |step l.length c p q z-CW4.tent w| ≤
        2*|z-w|+(1/D)*|q.κ| *|c| *cap q.v p := by
      change |CW4.tent z + (1/D)*q.κ*c*g - CW4.tent w| ≤ _
      rw [show CW4.tent z + (1/D)*q.κ*c*g - CW4.tent w =
          (CW4.tent z-CW4.tent w)+((1/D)*q.κ*c*g) by ring]
      exact Hadd.trans (add_le_add (CW4.tent_lip _ _) hg')
    change D*|step l.length c p q z-CW4.tent w| + |c| * capSum p l ≤ _
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hstep hD.le) _).trans ?_
    have he : D*(2*|z-w|+(1/D)*|q.κ| *|c| *cap q.v p) =
        2*D*|z-w|+|q.κ| *|c| *cap q.v p := by field_simp
    rw [he]
    simp only [capSum,List.map_cons,List.sum_cons,pow_succ]
    dsimp [D]; ring_nf; rfl

theorem scan_stability_same (ops : List BitOp) (c p z : ℝ)
    (hv : ∀ q ∈ ops, q.v ∈ Icc (0:ℝ) 1) :
    6*|scan c p ops z - CW4.tent^[ops.length] z| ≤ |c| * capSum p ops := by
  simpa using scan_stability ops c p z z hv

end CW3.DM
