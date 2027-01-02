import CW4.TwoPerturb
import CW4.TwoTopology

noncomputable section
namespace CW4
open Set

def LowerStatementTwo : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ f : Fin 2 → ℝ → ℝ, (∀ j, UnitC2 (f j)) ∧
    ∀ α : ℝ, 0 < α → α < 1 → ∀ n : Net α 1 2, BoundWidth 2 n →
      ∃ t ∈ seg, ∃ j, c ≤ |n.eval (vec1 t) j - f j t|

private def cubic (a b t : ℝ) : ℝ := (t-a)*(t-b)^2 / 10

private theorem cubic_unit {a b : ℝ} (ha : a ∈ seg) (hb : b ∈ seg) :
    UnitC2 (cubic a b) := by
  let d := fun t : ℝ => ((t-b)^2 + 2*(t-a)*(t-b))/10
  let e := fun t : ℝ => (4*(t-b)+2*(t-a))/10
  refine ⟨d,e,by unfold e; fun_prop, ?_⟩
  intro t ht
  have hd : HasDerivAt (cubic a b) (d t) t := by
    unfold cubic d
    convert (((hasDerivAt_id t).sub_const a).mul (((hasDerivAt_id t).sub_const b).pow 2)).div_const 10 using 1 <;> simp [id, Pi.pow_apply] <;> ring
  have he : HasDerivAt d (e t) t := by
    unfold d e
    convert ((((hasDerivAt_id t).sub_const b).pow 2).add
      ((((hasDerivAt_id t).sub_const a).const_mul 2).mul ((hasDerivAt_id t).sub_const b))).div_const 10 using 1 <;> simp [id, Pi.pow_apply] <;> ring
  have ha' : |t-a| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, ha.2], by linarith [ht.2,ha.1]⟩
  have hb' : |t-b| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1,hb.2],by linarith [ht.2,hb.1]⟩
  have hbb : |t-b|^2 ≤ 1 := by nlinarith [abs_nonneg (t-b)]
  have hab : |t-a| * |t-b| ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul ha' hb' (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have habb : |t-a| * |t-b|^2 ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul ha' hbb (sq_nonneg _) (by norm_num)
      _ = 1 := by ring
  refine ⟨hd.hasDerivWithinAt,he.hasDerivWithinAt, ?_, ?_, ?_⟩
  · unfold cubic
    rw [abs_div,abs_mul,abs_pow]
    norm_num
    rw [sq_abs] at habb
    linarith
  · unfold d
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)]
    have h := abs_add_le ((t-b)^2) (2*(t-a)*(t-b))
    rw [abs_pow,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<10)).2
    nlinarith
  · unfold e
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)]
    have h := abs_add_le (4*(t-b)) (2*(t-a))
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<10)).2
    linarith

private def target (j : Fin 2) : ℝ → ℝ :=
  if j = 0 then cubic (1/4) (3/4) else cubic (3/4) (1/4)

private theorem target_unit (j : Fin 2) : UnitC2 (target j) := by
  fin_cases j <;> simp only [target, Fin.zero_eta, Fin.isValue, if_true, Fin.reduceEq, if_false] <;>
    apply cubic_unit <;> constructor <;> norm_num

private def r : ℝ := 1/16

/-- On the two separated parameter intervals, a coordinate is dominant
on its own pair of faces. The estimates use only rational inequalities. -/
private theorem cubic_face (a b s t : ℝ) (hab : |a-b| = 1/2)
    (ht : t ∈ Icc (-r) r) (hs : s = -r ∨ s = r) :
    (s = -r → cubic a b (a+s) - cubic a b (b+t) < -1/2000) ∧
    (s = r → 1/2000 < cubic a b (a+s) - cubic a b (b+t)) := by
  have hsabs : |s| = r := by rcases hs with h|h <;> rw [h] <;> norm_num [r]
  have htAbs : |t| ≤ r := abs_le.mpr ht
  have hl : 7/16 ≤ |a-b+s| := by
    have h := abs_add_le (a-b+s) (-s)
    rw [show a-b+s + -s = a-b by ring, hab, abs_neg, hsabs] at h
    unfold r at h
    linarith
  have hu : |b-a+t| ≤ 9/16 := by
    have hh := abs_add_le (b-a) t
    rw [abs_sub_comm b a, hab] at hh
    unfold r at htAbs
    linarith
  have hlsq : (7/16 : ℝ)^2 ≤ (a-b+s)^2 := by
    have H := mul_le_mul hl hl (by norm_num : (0:ℝ) ≤ 7/16) (abs_nonneg _)
    rw [← sq, ← sq, sq_abs] at H
    exact H
  have htsq : t^2 ≤ r^2 := by
    have H := mul_le_mul htAbs htAbs (abs_nonneg _) (by norm_num [r] : 0 ≤ r)
    rw [← sq, ← sq, sq_abs] at H
    exact H
  have hsmall : |(b-a+t)*t^2| ≤ 9/4096 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    calc
      _ ≤ (9/16 : ℝ) * r^2 := mul_le_mul hu htsq (sq_nonneg _) (by norm_num)
      _ = _ := by norm_num [r]
  have hsmall' := abs_le.mp hsmall
  have hformula : cubic a b (a+s) - cubic a b (b+t) =
      (s*(a-b+s)^2 - (b-a+t)*t^2)/10 := by unfold cubic; ring
  constructor
  · intro hs'
    rw [hformula, hs']
    rw [hs'] at hlsq
    unfold r at *
    linarith
  · intro hs'
    rw [hformula, hs']
    rw [hs'] at hlsq
    unfold r at *
    linarith

private theorem crossing_forces_noninjective (g : ℝ → V 2) (hg : Continuous g)
    (hc : ∀ t ∈ seg, ∀ j, |g t j - target j t| < 1/4000) :
    ¬ Function.Injective g := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p =>
    (g (1/4+p.1) 0 - g (3/4+p.2) 0,
     g (3/4+p.2) 1 - g (1/4+p.1) 1)
  have hF : Continuous F := by
    have h₀ : Continuous (fun t => g t 0) := (continuous_apply 0).comp hg
    have h₁ : Continuous (fun t => g t 1) := (continuous_apply 1).comp hg
    unfold F
    fun_prop
  have hleft (s : ℝ) (hs : s ∈ Icc (-r) r) : (1/4:ℝ)+s ∈ seg := by
    unfold seg; unfold r at hs; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hright (s : ℝ) (hs : s ∈ Icc (-r) r) : (3/4:ℝ)+s ∈ seg := by
    unfold seg; unfold r at hs; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hm : -r ∈ Icc (-r) r := ⟨le_rfl,by norm_num [r]⟩
  have hp : r ∈ Icc (-r) r := ⟨by norm_num [r],le_rfl⟩
  have hdiff (s t : ℝ) (hs : s ∈ Icc (-r) r) (ht : t ∈ Icc (-r) r) (j : Fin 2) :
      |(g (1/4+s) j - g (3/4+t) j) -
          (target j (1/4+s) - target j (3/4+t))| < 1/2000 := by
    rw [show (g (1/4+s) j - g (3/4+t) j) -
          (target j (1/4+s) - target j (3/4+t)) =
        (g (1/4+s) j - target j (1/4+s)) -
        (g (3/4+t) j - target j (3/4+t)) by ring]
    rw [sub_eq_add_neg]
    have h := abs_add_le (g (1/4+s) j - target j (1/4+s))
      (-(g (3/4+t) j - target j (3/4+t)))
    rw [abs_neg] at h
    exact h.trans_lt (by linarith [hc _ (hleft s hs) j, hc _ (hright t ht) j])
  have hL (t : ℝ) (ht : t ∈ Icc (-r) r) : (F (-r,t)).1 < 0 := by
    have h := (cubic_face (1/4) (3/4) (-r) t (by norm_num) ht (Or.inl rfl)).1 rfl
    have hd := abs_lt.mp (hdiff (-r) t hm ht 0)
    simp [target] at hd
    change g (1/4 + -r) 0 - g (3/4+t) 0 < 0
    linarith [hd.2]
  have hR (t : ℝ) (ht : t ∈ Icc (-r) r) : 0 < (F (r,t)).1 := by
    have h := (cubic_face (1/4) (3/4) r t (by norm_num) ht (Or.inr rfl)).2 rfl
    have hd := abs_lt.mp (hdiff r t hp ht 0)
    simp [target] at hd
    change 0 < g (1/4+r) 0 - g (3/4+t) 0
    linarith [hd.1]
  have hB (s : ℝ) (hs : s ∈ Icc (-r) r) : (F (s,-r)).2 < 0 := by
    have h := (cubic_face (3/4) (1/4) (-r) s (by norm_num) hs (Or.inl rfl)).1 rfl
    have hd := abs_lt.mp (hdiff s (-r) hs hm 1)
    norm_num [target] at hd
    change g (3/4 + -r) 1 - g (1/4+s) 1 < 0
    linarith [hd.1]
  have hT (s : ℝ) (hs : s ∈ Icc (-r) r) : 0 < (F (s,r)).2 := by
    have h := (cubic_face (3/4) (1/4) r s (by norm_num) hs (Or.inr rfl)).2 rfl
    have hd := abs_lt.mp (hdiff s r hs hp 1)
    norm_num [target] at hd
    change 0 < g (3/4+r) 1 - g (1/4+s) 1
    linarith [hd.2]
  obtain ⟨s,hs,t,ht,hz⟩ := poincare_miranda₂ F r (by norm_num [r]) hF hL hR hB hT
  intro hi
  have hxy : g (1/4+s) = g (3/4+t) := by
    have h0 := congrArg Prod.fst hz
    have h1 := congrArg Prod.snd hz
    change g (1/4+s) 0 - g (3/4+t) 0 = 0 at h0
    change g (3/4+t) 1 - g (1/4+s) 1 = 0 at h1
    funext j
    fin_cases j <;> simp_all [sub_eq_zero]
  have he := hi hxy
  unfold r at hs ht
  linarith [hs.2,ht.1]

theorem lower_two : LowerStatementTwo := by
  refine ⟨1/8000,by norm_num,target,target_unit,?_⟩
  intro α hα _ n hn
  by_contra! h
  obtain ⟨g,hg,hi,hclose⟩ := n.approx_injective_curve hα hn (1/8000) (by norm_num)
  apply crossing_forces_noninjective g hg _ hi
  intro t ht j
  have hp := hclose t ht j
  have hq := h t ht j
  calc
    |g t j - target j t| = |(g t j - n.eval (vec1 t) j) +
        (n.eval (vec1 t) j - target j t)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ < _ := by linarith

#print axioms CW4.lower_two
end CW4
