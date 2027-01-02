import CW3.Front
import CW3.DecodeMath
import CW3.RowScale

noncomputable section
namespace CW3.Front
open Set

theorem mix_in_box {a b l r s : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r)
    (hs : s ∈ Icc (0:ℝ) 1) : mix s a b ∈ Icc l r := by
  rcases ha with ⟨hal,har⟩; rcases hb with ⟨hbl,hbr⟩; rcases hs with ⟨hsl,hsr⟩
  unfold mix; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hsr) (sub_nonneg.mpr hal),
    mul_nonneg hsl (sub_nonneg.mpr hbl),mul_nonneg (sub_nonneg.mpr hsr) (sub_nonneg.mpr har),
    mul_nonneg hsl (sub_nonneg.mpr hbr)]

theorem poly_bounds {a b : ℕ → ℝ} {k : ℕ} {x l r : ℝ}
    (ha : Inc a k) (hx : x ∈ Icc (a 0) (a (k+1)))
    (hb : ∀ j≤k+1, b j ∈ Icc l r) : poly a b k x ∈ Icc l r := by
  obtain ⟨i,hi,s,hs,he⟩ := exists_cell ha hx
  rw [he,poly_mix ha hi hs]; exact mix_in_box (hb i (by omega)) (hb (i+1) (by omega)) hs

theorem znode_box {n : ℕ} (hn : 0<n) {b : ℕ → ℝ} {μ : ℝ} (hm : 0<μ)
    (hb : ∀ j < n, b j+2*μ < b (j+1)) {i : ℕ} (hi : i≤2*n-2+1) :
    znode b μ i ∈ Icc (b 0+μ) (b n-μ) := by
  have hz := znode_inc hn hm hb
  have hlo := inc_le (i:=0) hz (Nat.zero_le i) hi
  have hup := inc_le hz hi (le_rfl : 2*n-2+1 ≤ 2*n-2+1)
  constructor
  · simpa [znode,alt] using hlo
  · rw [show 2*n-2+1=2*(n-1)+1 by omega] at hup
    simp only [znode,alt_odd,Nat.sub_add_cancel hn] at hup
    exact hup

theorem pack_mix (bs : List Bool) (s v w : ℝ) :
    DM.pack bs (mix s v w) = mix s (DM.pack bs v) (DM.pack bs w) := by
  have hh (y : ℝ) : DM.pack bs y = DM.pack bs 0 + DM.orient bs*y/(6*2^bs.length) := by
    simpa only [zero_add] using DM.pack_add bs 0 y
  rw [hh (mix s v w),hh v,hh w]
  unfold mix; ring

theorem packed_node_box {n : ℕ} (hn : 0<n) {b : ℕ → ℝ} {μ : ℝ} (hm : 0<μ)
    (hb : ∀ j < n, b j+2*μ < b (j+1)) (bits : ℕ → List Bool)
    (hr : ∀ z ∈ Icc (b 0+μ) (b n-μ), ∀ t ∈ Icc (0:ℝ) 1, |z-t-1/2| ≤ 21/8)
    {i : ℕ} (hi : i≤2*n-2+1) :
    cnode b μ (fun j => DM.pack (bits j)) i ∈ Icc (0:ℝ) 1 := by
  let j := i/2
  have H (z t : ℝ) (hz : z ∈ Icc (b 0+μ) (b n-μ)) (ht : t ∈ Icc (0:ℝ) 1) :
      DM.pack (bits j) (z-t) ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := DM.pack_margin (bits j) (hr z hz t ht)
    have hp : 0 ≤ 1/((16:ℝ)*2^(bits j).length) := by positivity
    constructor <;> linarith
  have hz := znode_box hn hm hb hi
  rcases (show i=2*j ∨ i=2*j+1 by dsimp [j]; omega) with he|he
  · rw [he] at hz ⊢; simp only [cnode,znode,alt_even] at hz ⊢
    exact H _ _ hz (phase_mem j ⟨le_rfl,by norm_num⟩)
  · rw [he] at hz ⊢; simp only [cnode,znode,alt_odd] at hz ⊢
    exact H _ _ hz (phase_mem j ⟨by norm_num,le_rfl⟩)

theorem packed_bounds {n : ℕ} (hn : 0<n) {τ μ : ℝ} (ht : 0<τ) (hgap : 2*τ<1/(n:ℝ))
    {b : ℕ → ℝ} (hm : 0<μ) (hb : ∀ j < n, b j+2*μ < b (j+1)) (bits : ℕ → List Bool)
    (hr : ∀ z ∈ Icc (b 0+μ) (b n-μ), ∀ t ∈ Icc (0:ℝ) 1, |z-t-1/2| ≤ 21/8)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    let k := 2*n-2
    let Z := poly (xnode n τ) (znode b μ) k (scaled τ x)
    let z₀ := poly (xnode n τ) (cnode b μ (fun j => DM.pack (bits j))) k (scaled τ x)
    Z ∈ Icc (b 0+μ) (b n-μ) ∧ z₀ ∈ Icc (0:ℝ) 1 := by
  intro k Z z₀
  have ha := xnode_inc hn ht hgap k
  have he := scaled_mem hn hgap hx
  exact ⟨poly_bounds ha he (fun _ hi => znode_box hn hm hb hi),
    poly_bounds ha he (fun _ hi => packed_node_box hn hm hb bits hr hi)⟩

/-- A single verified package of mesh inequalities for the stretched coarse rows. -/
theorem numeric {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m : ℕ} (hn : 46 ≤ n) (hm : 2 ≤ m) :
    let η := Approx.eta (n*m)
    let τ := η/10000
    let b := Approx.coarse f n m
    0 < τ ∧ 2*τ < 1/(n:ℝ) ∧ (∀ j < n, b j+2*τ < b (j+1)) ∧
      ∀ z ∈ Icc (b 0+τ) (b n-τ), ∀ t ∈ Icc (0:ℝ) 1,
        |z-t-1/2| ≤ 5/2+η/4 := by
  intro η τ b
  have hn0 : 0<n := by omega
  have hm0 : 0 < m := by omega
  have hM0 := Nat.mul_pos hn0 hm0
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hN : 0 < (n:ℝ) := by positivity
  have hp := Approx.h_pos hM0
  have he := Approx.eta_pos hM0
  have hsmall : Approx.h (n*m) ≤ 1 := by
    dsimp [Approx.h]; apply (div_le_one (by positivity)).mpr
    exact_mod_cast hM0
  have hmN : (n:ℝ) ≤ (n*m:ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_right n hm0
  have hu : Approx.h (n*m) ≤ 1/(n:ℝ) := by
    unfold Approx.h; exact one_div_le_one_div_of_le hN hmN
  have hη : η ≤ 1/(n:ℝ) := by
    change (Approx.h (n*m))^2 ≤ _
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hsmall)]
  have ht : 0<τ := by dsimp [τ]; positivity
  refine ⟨ht,by dsimp [τ]; linarith [one_div_pos.mpr hN],?_,?_⟩
  · intro j hj
    have hh := Approx.coarse_gap hf hn0 hm0 (i:=j) (j:=j+1) (by omega) (by omega)
    push_cast at hh; rw [show (j:ℝ)+1-j=1 by ring] at hh
    have hbound : (1-Approx.h (n*m)/2)*(1/(n:ℝ)) ≥ (1/2)*(1/(n:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    dsimp [b,τ]; linarith [one_div_pos.mpr hN]
  · intro z hz t htm
    have h0 := (Approx.coarse_bound hf (j:=0) hn0 hm0 (Nat.zero_le n)).1
    have h1 := (Approx.coarse_bound hf (j:=n) hn0 hm0 le_rfl).2
    change -1-η/4 ≤ b 0 at h0; change b n ≤ 3+η/4 at h1
    rcases hz with ⟨hzl,hzr⟩; rcases htm with ⟨htl,htr⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end CW3.Front
