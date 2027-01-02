import CW3.Green

noncomputable section
namespace CW3.Approx

/-- The unquantized interpolant with L internal knots; it serves small depths. -/
def plain (f : ℝ → ℝ) (L : ℕ) (x : ℝ) :=
  hingeReadout (fun i => f (atGrid (L+1) i)) L (((L+1:ℕ):ℝ)*x)

theorem plain_error {f : ℝ → ℝ} (hf : CW4.UnitC2 f) (L : ℕ)
    {x : ℝ} (hx : x∈CW4.seg) : |plain f L x - f x| ≤ eta (L+1)/8 := by
  let M := L+1
  have hM : 0<M := by dsimp [M]; omega
  obtain ⟨r,hr,hr₀,hr₁⟩ := cell_cover hM hx
  have hrL : r ≤ L := by dsimp [M] at hr; omega
  let t := (M:ℝ)*x-r
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by constructor <;> dsimp [t] <;> linarith
  have he : atGrid M (r+1)-atGrid M r = h M := by rw [atGrid_succ]; ring
  have hab : atGrid M r ≤ atGrid M (r+1) := by linarith [h_pos hM]
  have ha := chord_lift hf (atGrid_mem hM hr.le) (atGrid_mem hM hr) hab ht
  have hx' : lin t (atGrid M r) (atGrid M (r+1)) = x := by
    unfold lin atGrid h t; push_cast; field_simp; ring
  rw [show lift f (lin t (atGrid M r) (atGrid M (r+1))) -
      lin t (lift f (atGrid M r)) (lift f (atGrid M (r+1))) =
      f (lin t (atGrid M r) (atGrid M (r+1))) -
       lin t (f (atGrid M r)) (f (atGrid M (r+1))) by simp [lift,lin]; ring,
      hx',he,abs_sub_comm] at ha
  change |hingeReadout (fun i => f (atGrid M i)) L ((M:ℝ)*x)-f x| ≤ (h M)^2/8
  rwa [hinge_cell _ r L hrL hr₀ hr₁]

theorem plain_budget {L : ℕ} (hL : 1≤L) (hsmall : L≤719) :
    eta (L+1)/8 ≤ 70000/(L:ℝ)^4 := by
  have hLp : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hmax : (L:ℝ)≤719 := by exact_mod_cast hsmall
  have hm : (0:ℝ)<(L+1) := by positivity
  unfold eta h
  push_cast
  field_simp
  have hsq := pow_le_pow_left₀ hLp.le hmax 2
  have h3 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (L:ℝ))
  nlinarith [sq_nonneg (L:ℝ)]

end CW3.Approx
