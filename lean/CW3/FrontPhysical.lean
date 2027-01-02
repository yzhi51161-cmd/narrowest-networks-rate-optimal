import CW3.FrontBounds

noncomputable section
namespace CW3.Front
open Set

def rad (n m : ℕ) : ℝ := Approx.eta (n*m)/10000
def addr (f : ℝ → ℝ) (n m : ℕ) (x : ℝ) :=
  poly (xnode n (rad n m)) (znode (Approx.coarse f n m) (rad n m))
    (2*n-2) (scaled (rad n m) x)
def code (f : ℝ → ℝ) (n m : ℕ) (bits : ℕ → List Bool) (x : ℝ) :=
  poly (xnode n (rad n m)) (cnode (Approx.coarse f n m) (rad n m) (fun j => DM.pack (bits j)))
    (2*n-2) (scaled (rad n m) x)
def U (f : ℝ → ℝ) (n m : ℕ) (bits : ℕ → List Bool) (Z : ℝ) :=
  poly (znode (Approx.coarse f n m) (rad n m)) (cnode (Approx.coarse f n m) (rad n m)
    (fun j => DM.pack (bits j))) (2*n-2) Z
def readPhase (f : ℝ → ℝ) (n m : ℕ) (bits : ℕ → List Bool) (K : ℕ) (x : ℝ) :=
  addr f n m x - (6*((CW4.tent^[K]) (code f n m bits x) -1/2)+1/2)

theorem eta_small {n m : ℕ} (hn : 46 ≤ n) (hm : 2 ≤ m) : Approx.eta (n*m) ≤ 1/16 := by
  have hM : 4 ≤ n*m := le_trans (by omega : 4 ≤ n) (Nat.le_mul_of_pos_right n (by omega))
  have h' : (4:ℝ) ≤ (n*m:ℕ) := by exact_mod_cast hM
  have h1 : Approx.h (n*m) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) h'
  have h0 := (Approx.h_pos (by omega : 0<n*m)).le
  unfold Approx.eta
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0≤1/4+Approx.h (n*m))]

theorem tent_iter_mem (K : ℕ) {z : ℝ} (hz : z∈Icc (0:ℝ) 1) :
    CW4.tent^[K] z ∈ Icc (0:ℝ) 1 := by
  induction K generalizing z with
  | zero => exact hz
  | succ K ih =>
    rw [Function.iterate_succ_apply]; exact ih (CW4.tent_unit hz)

/-- All inputs, including grid boundaries, with the actual code, address and
phase passed on to the perturbed scan. -/
theorem physical_input {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m : ℕ} (hn : 46 ≤ n) (hm : 2 ≤ m)
    (bits : ℕ → List Bool) (K : ℕ) (hlen : ∀ j < n, (bits j).length=K)
    {x : ℝ} (hx : x ∈ CW4.seg) :
    let b := Approx.coarse f n m
    let μ := rad n m
    let Z := addr f n m x
    let z := code f n m bits x
    let p := readPhase f n m bits K x
    z = U f n m bits Z ∧
    Z∈Icc (b 0+μ) (b n-μ) ∧ z∈Icc (0:ℝ) 1 ∧ p∈Icc (-(23/5:ℝ)) (28/5) ∧
    ((∃ j<n, ∃ s∈Icc (0:ℝ) 1, |x-((j:ℝ)+s)/n|≤2*μ ∧
      Z=mix s (b j+μ) (b (j+1)-μ) ∧ z=DM.pack (bits j) (Z-phase j s) ∧ p=phase j s) ∨
     ∃ j, 0<j ∧ j<n ∧ |x-(j:ℝ)/n|≤2*μ ∧ |Z-b j|≤μ) := by
  intro b μ Z z p
  obtain ⟨hm0,hnd,hb,hr⟩ := numeric hf hn hm
  have hn0 : 0<n := by omega
  have hmp : 0 < m := by omega
  have hs := eta_small hn hm
  have hr' (Z₁ : ℝ) (hZ : Z₁ ∈ Icc (b 0+μ) (b n-μ)) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      |Z₁-t-1/2| ≤ 21/8 := by linarith [hr Z₁ hZ t ht]
  have lo := loader hn0 hm0 hnd hm0 hb (fun j => DM.pack (bits j)) (fun j => pack_mix (bits j)) hx
  have hrange := packed_bounds hn0 hm0 hnd hm0 hb bits hr' hx
  change Z ∈ Icc (b 0+μ) (b n-μ) ∧ z ∈ Icc (0:ℝ) 1 at hrange
  obtain ⟨hz,hu⟩ := hrange
  refine ⟨lo.1,hz,hu,?_,?_⟩
  · have hl := (Approx.coarse_bound hf (j:=0) hn0 hmp (by omega)).1
    have hh := (Approx.coarse_bound hf (j:=n) hn0 hmp le_rfl).2
    have hμ : 0≤μ := hm0.le
    change -1-Approx.eta (n*m)/4 ≤ b 0 at hl
    change b n≤3+Approx.eta (n*m)/4 at hh
    have tl := tent_iter_mem K hu
    obtain ⟨hl',hh'⟩ := hz
    change Z-(6*((CW4.tent^[K]) z -1/2)+1/2) ∈ _
    constructor <;> linarith [tl.1,tl.2]
  · rcases lo.2 with ⟨j,hj,s,hu,hxq,hzq,hzC⟩|bad
    · left
      refine ⟨j,hj,s,hu,hxq,hzq,hzC,?_⟩
      have HC : z = DM.pack (bits j) (Z-phase j s) := hzC
      have H := DM.plain_pack (bits j) (hr' Z hz (phase j s) (phase_mem j hu))
      rw [hlen j hj, ← HC] at H
      change Z-(6*((CW4.tent^[K]) z-1/2)+1/2) = _
      rw [H]; ring
    · exact Or.inr bad

end CW3.Front
