import CW3.SharpChord
import CW3.Quantize
import CW4.Basic

noncomputable section
namespace CW3.Approx
open Set CW3.Analysis

def lift (f : ℝ → ℝ) (x : ℝ) : ℝ := f x + 2*x
def h (M : ℕ) : ℝ := 1/(M:ℝ)
def eta (M : ℕ) : ℝ := (h M)^2
def step (M : ℕ) : ℝ := eta M/2
def atGrid (M k : ℕ) : ℝ := (k:ℝ)*h M
def v (f : ℝ → ℝ) (M k : ℕ) : ℤ := round (lift f (atGrid M k) / step M)
def b (f : ℝ → ℝ) (M k : ℕ) : ℝ := step M * v f M k
def curvature (f : ℝ → ℝ) (M k : ℕ) : ℤ :=
  v f M (k+2) - 2*v f M (k+1) + v f M k
def lin (u a b : ℝ) : ℝ := (1-u)*a+u*b

theorem h_pos {M : ℕ} (hM : 0 < M) : 0 < h M := by unfold h; positivity
theorem eta_pos {M : ℕ} (hM : 0 < M) : 0 < eta M := by
  exact sq_pos_of_pos (h_pos hM)
theorem step_pos {M : ℕ} (hM : 0 < M) : 0 < step M := by
  exact half_pos (eta_pos hM)

theorem atGrid_mem {M k : ℕ} (hM : 0 < M) (hk : k ≤ M) : atGrid M k ∈ CW4.seg := by
  change 0 ≤ (k:ℝ)*(1/M) ∧ (k:ℝ)*(1/M) ≤ 1
  constructor
  · positivity
  · rw [← div_eq_mul_one_div, div_le_one (by exact_mod_cast hM)]
    exact_mod_cast hk

theorem atGrid_succ (M k : ℕ) : atGrid M (k+1) = atGrid M k + h M := by
  unfold atGrid; push_cast; ring

theorem unit_lipschitz {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {a b : ℝ}
    (ha : a ∈ CW4.seg) (hb : b ∈ CW4.seg) : |f b-f a| ≤ |b-a| := by
  obtain ⟨d,e,he,H⟩ := hf
  have bound {a b : ℝ} (ha : a ∈ CW4.seg) (hb : b ∈ CW4.seg) (hab : a ≤ b) :
      |f b-f a| ≤ b-a := by
    have hsub : Icc a b ⊆ CW4.seg := Icc_subset_Icc ha.1 hb.2
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' (C := 1) (f' := d)
      (fun t ht => ((H t (hsub ht)).1).mono hsub)
      (fun t ht => by simpa [Real.norm_eq_abs] using (H t (hsub (Ico_subset_Icc_self ht))).2.2.2.1)
      b (right_mem_Icc.mpr hab)
    simpa [Real.norm_eq_abs] using hh
  rcases le_total a b with hab|hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact bound ha hb hab
  · simpa only [abs_sub_comm (f b), abs_of_nonpos (sub_nonpos.mpr hba), neg_sub] using (bound hb ha hba)

theorem lift_gap {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {a b : ℝ}
    (ha : a ∈ CW4.seg) (hb : b ∈ CW4.seg) (hab : a ≤ b) :
    b-a ≤ lift f b-lift f a ∧ lift f b-lift f a ≤ 3*(b-a) := by
  have hp := unit_lipschitz hf ha hb
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hp
  rcases abs_le.mp hp with ⟨hl,hu⟩
  unfold lift; constructor <;> linarith

theorem chord_lift {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {a b u : ℝ}
    (ha : a ∈ CW4.seg) (hb : b ∈ CW4.seg) (hab : a ≤ b) (hu : u ∈ Icc (0:ℝ) 1) :
    |lift f (lin u a b)-lin u (lift f a) (lift f b)| ≤ (b-a)^2/8 := by
  obtain ⟨d,e,he,H⟩ := hf
  have hsub : Icc a b ⊆ CW4.seg := Icc_subset_Icc ha.1 hb.2
  have hfd : ContinuousOn f (Icc a b) := fun t ht => ((H t (hsub ht)).1.mono hsub).continuousWithinAt
  have hnbd {t : ℝ} (ht : t ∈ Ioo a b) : CW4.seg ∈ nhds t :=
    Icc_mem_nhds_iff.mpr (Ioo_subset_Ioo ha.1 hb.2 ht)
  have hc := chordUniform hab hu.1 hu.2 hfd
    (fun t ht => (H t (hsub (Ioo_subset_Icc_self ht))).1.hasDerivAt (hnbd ht))
    (fun t ht => (H t (hsub (Ioo_subset_Icc_self ht))).2.1.hasDerivAt (hnbd ht))
    (fun t ht => (H t (hsub (Ioo_subset_Icc_self ht))).2.2.2.2)
  convert hc using 2
  simp [lift,lin]; ring

theorem node_error {M : ℕ} (hM : 0 < M) (f : ℝ → ℝ) (k : ℕ) :
    |b f M k - lift f (atGrid M k)| ≤ eta M/4 := by
  have hs := step_pos hM
  let x := lift f (atGrid M k)
  have hh := abs_sub_round (x / step M)
  rw [abs_sub_comm] at hh
  calc
    _ = |step M * ((round (x / step M) : ℝ)-x/step M)| := by
      congr 1; dsimp [b,v,x]; field_simp
    _ = step M * |(round (x / step M) : ℝ)-x/step M| := by
      rw [abs_mul,abs_of_pos hs]
    _ ≤ step M * (1/2) := mul_le_mul_of_nonneg_left hh hs.le
    _ = _ := by unfold step; ring

theorem cell_error {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {M k : ℕ} (hM : 0 < M)
    (hk : k < M) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |lin u (b f M k) (b f M (k+1)) -
      lift f (lin u (atGrid M k) (atGrid M (k+1)))| ≤ 3*eta M/8 := by
  have ha := atGrid_mem hM hk.le
  have hb := atGrid_mem hM (show k+1 ≤ M by omega)
  have hd : atGrid M (k+1) - atGrid M k = h M := by rw [atGrid_succ]; ring
  have hab : atGrid M k ≤ atGrid M (k+1) := by linarith [h_pos hM]
  have hp := chord_lift hf ha hb hab hu
  rw [hd, abs_sub_comm] at hp
  have he := perturbedChord hu.1 hu.2 (node_error hM f k) (node_error hM f (k+1))
  have ht := abs_sub_le (lin u (b f M k) (b f M (k+1)))
    (lin u (lift f (atGrid M k)) (lift f (atGrid M (k+1))))
    (lift f (lin u (atGrid M k) (atGrid M (k+1))))
  apply ht.trans
  change |_ - _| + |_ - _| ≤ _
  linarith [show (h M)^2=eta M by rfl, show
    |lin u (b f M k) (b f M (k+1)) - lin u (lift f (atGrid M k)) (lift f (atGrid M (k+1)))| ≤ eta M/4 from he]

theorem second_bound {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {M k : ℕ} (hM : 0 < M)
    (hk : k+2 ≤ M) : -3 ≤ curvature f M k ∧ curvature f M k ≤ 3 := by
  let x := atGrid M k
  let y := atGrid M (k+1)
  let z := atGrid M (k+2)
  have hy : y=x+h M := atGrid_succ M k
  have hz : z=y+h M := atGrid_succ M (k+1)
  have hxz : x ≤ z := by linarith [h_pos hM]
  have hc := chord_lift hf (atGrid_mem hM (show k ≤ M by omega)) (atGrid_mem hM hk)
    hxz (u:=1/2) (by constructor <;> norm_num)
  change |lift f (lin (1/2) x z)-lin (1/2) (lift f x) (lift f z)| ≤ (z-x)^2/8 at hc
  rw [show lin (1/2) x z = y by unfold lin; linarith, show z-x=2*h M by linarith] at hc
  rcases abs_le.mp hc with ⟨hl,hu⟩
  unfold lin at hl hu
  have hs := step_pos hM
  have msg : |lift f z / step M -2*(lift f y / step M)+lift f x / step M| ≤ 2 := by
    rw [show lift f z / step M -2*(lift f y / step M)+lift f x / step M =
      (lift f z-2*lift f y+lift f x)/step M by ring,abs_div,abs_of_pos hs,div_le_iff₀ hs]
    apply abs_le.mpr
    unfold step eta
    constructor <;> nlinarith
  rcases abs_le.mp msg with ⟨ml,mu⟩
  let X:=lift f x / step M; let Y:=lift f y / step M; let Z:=lift f z / step M
  have bX:=roundBand X; have bY:=roundBand Y; have bZ:=roundBand Z
  change -2 ≤ Z-2*Y+X at ml
  change Z-2*Y+X ≤ 2 at mu
  have lo : (-4:ℝ) < (round Z:ℝ)-2*(round Y:ℝ)+(round X:ℝ) := by linarith
  have hi : (round Z:ℝ)-2*(round Y:ℝ)+(round X:ℝ) < 4 := by linarith
  have lo' : (-4:ℤ)<curvature f M k := by exact_mod_cast lo
  have hi' : curvature f M k < 4 := by exact_mod_cast hi
  omega

theorem b_gap {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {M k l : ℕ} (hM : 0 < M)
    (hkl : k ≤ l) (hl : l ≤ M) : atGrid M l - atGrid M k - eta M/2 ≤ b f M l - b f M k := by
  have ht : atGrid M k ≤ atGrid M l := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) (h_pos hM).le
  have hg := (lift_gap hf (atGrid_mem hM (hkl.trans hl)) (atGrid_mem hM hl) ht).1
  have h₁ := abs_le.mp (node_error hM f k)
  have h₂ := abs_le.mp (node_error hM f l)
  linarith

theorem b_slope {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {M k : ℕ} (hM : 0 < M)
    (hk : k < M) : (1-h M/2)*h M ≤ b f M (k+1)-b f M k := by
  have hg:=b_gap hf hM (show k≤k+1 by omega) (show k+1≤M by omega)
  rw [atGrid_succ] at hg; unfold eta at hg; linarith

end CW3.Approx
