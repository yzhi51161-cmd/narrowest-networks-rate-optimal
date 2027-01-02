import CW4.Basic

noncomputable section
namespace CW4
open Set

/-- A two-register affine instruction, written by rows. -/
def aff2 (a b c d e f : ℝ) : Aff 2 2 where
  toFun x := vec2 (a*x 0 + b*x 1 + c) (d*x 0 + e*x 1 + f)
  linear := {
    toFun := fun x => vec2 (a*x 0 + b*x 1) (d*x 0 + e*x 1)
    map_add' := by intro x y; funext i; fin_cases i <;> simp [vec2] <;> ring
    map_smul' := by intro s x; funext i; fin_cases i <;> simp [vec2] <;> ring }
  map_vadd' := by
    intro x v; funext i; fin_cases i <;> simp [vec2] <;> ring

@[simp] theorem aff2_zero (a b c d e f : ℝ) (x : V 2) :
    aff2 a b c d e f x 0 = a*x 0 + b*x 1 + c := rfl
@[simp] theorem aff2_one (a b c d e f : ℝ) (x : V 2) :
    aff2 a b c d e f x 1 = d*x 0 + e*x 1 + f := rfl

def planeShear (g : ℝ → ℝ) (z : V 2) : V 2 := vec2 (z 0) (z 1 + g (z 0))
@[simp] theorem planeShear_zero (g : ℝ → ℝ) (z : V 2) :
    planeShear g z 0 = z 0 := rfl
@[simp] theorem planeShear_one (g : ℝ → ℝ) (z : V 2) :
    planeShear g z 1 = z 1 + g (z 0) := rfl

theorem continuous_planeShear (g : ℝ → ℝ) (hg : Continuous g) : Continuous (planeShear g) := by
  apply continuous_pi; intro i; fin_cases i
  · exact continuous_apply _
  · exact (continuous_apply _).add (hg.comp (continuous_apply _))

theorem rho_pos_branch {α t : ℝ} (ha : α ≤ 1) (ht : 0 ≤ t) : rho α t = t := by
  unfold rho; apply max_eq_left; nlinarith [mul_nonneg (sub_nonneg.mpr ha) ht]
theorem rho_neg_branch {α t : ℝ} (ha : α ≤ 1) (ht : t ≤ 0) : rho α t = α*t := by
  unfold rho; apply max_eq_right; nlinarith [mul_nonneg (sub_nonneg.mpr ha) (neg_nonneg.mpr ht)]

theorem rho_recover {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℝ) :
    rho α (-(rho α t)) = -α*t ∧
    rho α t + rho α (-(rho α t)) = (1-α)*max t 0 := by
  rcases le_total 0 t with ht | ht
  · rw [rho_pos_branch h1.le ht, rho_neg_branch h1.le (neg_nonpos.mpr ht),
        max_eq_left ht]; constructor <;> ring
  · rw [rho_neg_branch h1.le ht, rho_pos_branch h1.le (by nlinarith [mul_nonpos_of_nonneg_of_nonpos h0.le ht]),
        max_eq_right ht]; constructor <;> ring

def hingeNet (α τ c B : ℝ) : Net α 2 2 :=
  let k := c/(1-α)
  .layer (aff2 1 0 (-τ) 0 1 B) <|
  .layer (aff2 (-1) 0 0 k 1 0) <|
  .out (aff2 (-(1/α)) 0 τ k 1 (-B))

theorem hingeNet_widths (α τ c B : ℝ) : (hingeNet α τ c B).widths = [2,2] := rfl

theorem hingeNet_correct {α τ c B : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (x : V 2) (hB₀ : 0 ≤ x 1 + B)
    (hB₁ : 0 ≤ c/(1-α)*rho α (x 0-τ) + (x 1+B)) :
    (hingeNet α τ c B).eval x = planeShear (fun t => c*max (t-τ) 0) x := by
  obtain ⟨hrec,hpos⟩ := rho_recover h0 h1 (x 0-τ)
  have ha : α ≠ 0 := ne_of_gt h0
  have hb : 1-α ≠ 0 := ne_of_gt (sub_pos.mpr h1)
  funext i
  fin_cases i
  · change (hingeNet α τ c B).eval x 0 = x 0
    simp only [hingeNet, Net.eval, aff2_zero, aff2_one, act, one_mul,
        zero_mul, add_zero, zero_add, neg_one_mul, one_div, planeShear_zero,
        ← sub_eq_add_neg, hrec]
    field_simp; ring
  · change (hingeNet α τ c B).eval x 1 = x 1+c*max (x 0-τ) 0
    simp only [hingeNet, Net.eval, aff2_zero, aff2_one, act, one_mul,
        zero_mul, add_zero, zero_add, neg_one_mul, planeShear_one, ← sub_eq_add_neg,
        rho_pos_branch h1.le hB₀, rho_pos_branch h1.le hB₁]
    field_simp [hb]
    linear_combination c*hpos

/-- A single hinge shear is exact on any prescribed compact set, using
exactly two genuine hidden layers with a common slope. -/
theorem hinge_exact (α τ c : ℝ) (h0 : 0 < α) (h1 : α < 1) (K : Set (V 2)) (hK : IsCompact K) :
    ∃ n : Net α 2 2, n.widths = [2,2] ∧ ∀ x ∈ K, n.eval x = planeShear (fun t => c*max (t-τ) 0) x := by
  let F := fun x : V 2 => max (-(x 1)) (-(c/(1-α)*rho α (x 0-τ) + x 1))
  have hc : Continuous F := by unfold F rho; fun_prop
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨hingeNet α τ c B, rfl, ?_⟩
  intro x hx
  have hb : F x ≤ B := hB ⟨x,hx,rfl⟩
  have hb0 : -(x 1) ≤ B := (le_max_left _ _).trans hb
  have hb1 : -(c/(1-α)*rho α (x 0-τ) + x 1) ≤ B := (le_max_right _ _).trans hb
  apply hingeNet_correct h0 h1 <;> linarith

end CW4
