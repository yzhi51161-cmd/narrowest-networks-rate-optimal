import CW2.GroupTable
import CW2.PeriodicStatic

noncomputable section
namespace CW2.GroupTable
open Dyadic

def meanValue (p : CellPass) (γ z : ℝ) : ℝ :=
  p.amp*((altTeeth p.scale p.offset (p.scale-γ) p.blocks).run (z+p.scale/2) +
    (altTeeth p.scale p.offset (p.scale-γ) p.blocks).run (z-p.scale/2))

def planeAmp (h : ℝ) (r b : ℕ) : ℝ := radius h r/2^(b+1)

def ampTotal (h : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | b+1 => ampTotal h r b + planeAmp h r b

def staticLevel (h : ℝ) (r m : ℕ) (γ : ℝ) : HingeSum :=
  let a := (2:ℝ)^r
  (altTeeth a (2*a) (2*a-γ) m).scale (-2*ampTotal h r (nbits r))

def staticWord (h : ℝ) : ℕ → ℕ → ℝ → HingeSum
  | 0,r,γ => staticLevel h r 1 γ
  | R+1,r,γ => (staticWord h R (r+1) γ).plus (staticLevel h r (2^(R+1)) γ)

theorem static_knots (h : ℝ) (R r : ℕ) (γ : ℝ) :
    (staticWord h R r γ).knots.length = 3*(2^(R+1)-1) := by
  induction R generalizing r with
  | zero => simp [staticWord,staticLevel]
  | succ R ih =>
    simp only [staticWord,HingeSum.plus_length,ih,staticLevel,HingeSum.scale_length,altTeeth_knots]
    have hp : 0 < 2^(R+1) := by positivity
    rw [pow_succ (2:ℕ) (R+1)]
    omega

theorem static_outer (h : ℝ) (R r : ℕ) {γ z : ℝ} (hg : 0 < γ) (h1 : γ < 1)
    (hz : z ≤ γ/2 ∨ 4*(2:ℝ)^(R+r)-γ/2 ≤ z) : (staticWord h R r γ).run z=0 := by
  have hs (r k : ℕ) (he : z ≤ γ/2 ∨ 4*(2:ℝ)^(k+r)-γ/2 ≤ z) :
      (staticLevel h r (2^k) γ).run z=0 := by
    have ha : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
    have hed : edge ((2:ℝ)^r) (2^k)=4*(2:ℝ)^(k+r) := by simp [edge,pow_add];ring
    rw [staticLevel,HingeSum.run_scale,wideTeeth_outer hg (lt_of_lt_of_le h1 ha) _ (by rwa [hed]),mul_zero]
  induction R generalizing r with
  | zero => exact hs r 0 hz
  | succ R ih =>
    rw [staticWord,HingeSum.run_plus,hs r (R+1) hz,add_zero]
    exact ih (r+1) (by simpa only [show R+(r+1)=R+1+r by omega] using hz)

theorem pair_mean (h γ z : ℝ) (r m b : ℕ) (rows : ℕ→ℕ→ℝ) :
    meanValue (pass h r m b rows false) γ z+meanValue (pass h r m b rows true) γ z =
      planeAmp h r b*signedMeanSum ((2:ℝ)^r) γ m z := by
  simp only [meanValue,pass,Table.pass,Bool.false_eq_true,if_false,if_true,signedMeanSum,planeAmp]
  ring

theorem level_mean (h γ z : ℝ) (r m b : ℕ) (rows : ℕ→ℕ→ℝ) :
    ((level h r m rows b).map (fun p=>meanValue p γ z)).sum =
      ampTotal h r b*signedMeanSum ((2:ℝ)^r) γ m z := by
  induction b with
  | zero => simp [level,ampTotal]
  | succ b ih =>
    simp only [level,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,ih,pair_mean,ampTotal,add_mul]

private theorem in_block {a z : ℝ} (m : ℕ) (hz : 0 < z) (hz' : z < edge a m) :
    ∃ j < m, edge a j ≤ z ∧ z ≤ edge a (j+1) := by
  induction m with
  | zero => simp [edge] at hz'; linarith
  | succ m ih =>
    rcases lt_or_ge z (edge a m) with h|h
    · obtain ⟨j,hj,h1,h2⟩ := ih h
      exact ⟨j,by omega,h1,h2⟩
    · exact ⟨m,by omega,h,hz'.le⟩

theorem uniform_wide_error {a γ : ℝ} (hg : 0 < γ) (ha : γ < a) (m : ℕ) (z : ℝ) :
    |signedMeanSum a γ m z-2*(altTeeth a (2*a) (2*a-γ) m).run z| ≤ 5*γ/a := by
  by_cases h : z ≤ γ/2 ∨ edge a m-γ/2 ≤ z
  · rw [signedMeanSum_outer hg ha m h,wideTeeth_outer hg ha m h]
    simp only [mul_zero,sub_zero,abs_zero]
    have ha0 : 0 < a := lt_trans hg ha
    positivity
  · push_neg at h
    obtain ⟨j,hj,hz,hz'⟩ := in_block (a:=a) m (z:=z) (by linarith) (by linarith)
    exact signedMeanSum_wide_error hg ha m j hj hz hz'

private def sumM (l : List CellPass) (γ z : ℝ) := (l.map fun p=>meanValue p γ z).sum
private def sumA (l : List CellPass) (γ : ℝ) (i : ℕ) (z : ℝ) := (l.map fun p=>altValue p γ i z).sum

private theorem err_add {a b c d x : ℝ} (ha : |a| ≤ c*x) (hb : |b| ≤ d*x) :
    |a+b| ≤ (c+d)*x := (abs_add_le _ _).trans (by rw [add_mul];exact add_le_add ha hb)

private theorem single_mean_bound (h : ℝ) (r m : ℕ) (rows : ℕ→ℕ→ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z γ, 0 < γ → γ < 1 →
    |sumM (level h r m rows (nbits r)) γ z+(staticLevel h r m γ).run z| ≤ C*γ := by
  let S := ampTotal h r (nbits r)
  let a := (2:ℝ)^r
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  refine ⟨|S| *(5/a),by positivity,?_⟩
  intro z γ hg h1
  rw [sumM,level_mean,staticLevel,HingeSum.run_scale]
  change |S*signedMeanSum a γ m z+(-2*S)*(altTeeth a (2*a) (2*a-γ) m).run z| ≤ _
  rw [show S*signedMeanSum a γ m z+(-2*S)*(altTeeth a (2*a) (2*a-γ) m).run z =
    S*(signedMeanSum a γ m z-2*(altTeeth a (2*a) (2*a-γ) m).run z) by ring,abs_mul]
  calc
    _ ≤ |S| *(5*γ/a) := mul_le_mul_of_nonneg_left (uniform_wide_error hg (h1.trans_le ha) m z) (abs_nonneg _)
    _ = _ := by ring

private theorem raw_mean_bound (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z γ, 0 < γ → γ < 1 →
    |sumM (raw h R r rows) γ z+(staticWord h R r γ).run z| ≤ C*γ := by
  induction R generalizing r rows with
  | zero => exact single_mean_bound h r 1 rows
  | succ R ih =>
    obtain ⟨C,hC,hh⟩ := ih (r+1) (fun i=>coarsen (rows i))
    obtain ⟨D,hD,hd⟩ := single_mean_bound h r (2^(R+1)) rows
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    intro z γ hg h1
    have e := err_add (hh z γ hg h1) (hd z γ hg h1)
    simpa only [raw,sumM,List.map_append,List.sum_append,staticWord,HingeSum.run_plus,
      add_assoc,add_left_comm,add_comm] using e

private theorem abs_sign (p : CellPass) (i j : ℕ) : |p.sign i j|=1 := by
  unfold CellPass.sign
  split <;> norm_num

private theorem single_alt_bound (p : CellPass) (ha : 1 ≤ p.scale) (i : ℕ) (z γ : ℝ)
    (hg : 0 < γ) (h1 : γ < 1) :
    |altValue p γ i z-altValue p 0 i z| ≤ ((p.blocks:ℝ)*(2* |p.amp|/p.scale))*γ := by
  let a := p.scale
  let c := fun j => edge a j+altOff a p.offset j
  have hga : γ < a := h1.trans_le ha
  have e (j : ℕ) : |p.amp*p.sign i j*altSign j*
      (tooth (c j) (a-γ) (z+a/2)-tooth (c j) (a-γ) (z-a/2)) -
      p.amp*p.sign i j*altSign j*(tooth (c j) a (z+a/2)-tooth (c j) a (z-a/2))|
 ≤ (2* |p.amp|/a)*γ := by
    let u := p.amp*p.sign i j*altSign j
    change |u*(_-_)-u*(_-_)| ≤ _
    rw [show u*(tooth (c j) (a-γ) (z+a/2)-tooth (c j) (a-γ) (z-a/2)) -
      u*(tooth (c j) a (z+a/2)-tooth (c j) a (z-a/2)) =
      u*((tooth (c j) (a-γ) (z+a/2)-tooth (c j) a (z+a/2))-
      (tooth (c j) (a-γ) (z-a/2)-tooth (c j) a (z-a/2))) by ring,abs_mul]
    have eu : |u|=|p.amp| := by simp [u,abs_mul,abs_sign,altSign_abs]
    rw [eu]
    calc
      _ ≤ |p.amp| *(γ/a+γ/a) := mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (tooth_shrink hg hga _ _) (tooth_shrink hg hga _ _))) (abs_nonneg _)
      _ = _ := by ring
  simp only [altValue,sub_zero,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range p.blocks, (2* |p.amp|/a)*γ := Finset.sum_le_sum (fun j _ => e j)
    _ = _ := by simp [a,mul_assoc]

private theorem list_alt_bound (l : List CellPass) (hl : ∀ p∈l,1 ≤ p.scale) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z γ, 0 < γ → γ < 1 → |sumA l γ i z-sumA l 0 i z| ≤ C*γ := by
  induction l with
  | nil => exact ⟨0,le_rfl,by simp [sumA]⟩
  | cons p ps ih =>
    have hp := hl p List.mem_cons_self
    obtain ⟨C,hC,hh⟩ := ih (fun q hq=>hl q (List.mem_cons_of_mem _ hq))
    refine ⟨(p.blocks:ℝ)*(2* |p.amp|/p.scale)+C,by positivity,?_⟩
    intro i z γ hg h1
    have he := err_add (single_alt_bound p hp i z γ hg h1) (hh i z γ hg h1)
    change |(altValue p γ i z+sumA ps γ i z) - (altValue p 0 i z+sumA ps 0 i z)| ≤ _
    rwa [show altValue p γ i z+sumA ps γ i z-(altValue p 0 i z+sumA ps 0 i z)=
      (altValue p γ i z-altValue p 0 i z)+(sumA ps γ i z-sumA ps 0 i z) by ring]

private theorem sumA_add_sumM (l : List CellPass) (γ : ℝ) (i : ℕ) (z : ℝ) :
    (l.map (fun p=>altValue p γ i z+meanValue p γ z)).sum=sumA l γ i z+sumM l γ z := by
  induction l with
  | nil => simp [sumA,sumM]
  | cons p ps ih =>
    change (altValue p γ i z+meanValue p γ z)+(ps.map _).sum=
      (altValue p γ i z+sumA ps γ i z)+(meanValue p γ z+sumM ps γ z)
    rw [ih]; ring

theorem corrected_error (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i z γ, 0 < γ → γ < 1 →
    |(∑ g ∈ Finset.range 7, ((group h R 0 rows g).map (fun p=>altValue p γ i z+meanValue p γ z)).sum)
      +(staticWord h R 0 γ).run z - Table.direction i*rowDetails h R 0 (rows i) z| ≤ C*γ := by
  have hs : ∀ p∈raw h R 0 rows,1 ≤ p.scale := by
    intro p hp
    have hm : p.scale∈(Table.raw h R 0 rows).map CellPass.scale := by
      rw [←raw_project CellPass.scale (fun _ _=>rfl)]
      exact List.mem_map_of_mem hp
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
    rw [←he]; exact (Table.geometry h R 0 rows hq).2.1
  obtain ⟨A,hA,ha⟩ := list_alt_bound (raw h R 0 rows) hs
  obtain ⟨C,hC,hc⟩ := raw_mean_bound h R 0 rows
  refine ⟨A+C,add_nonneg hA hC,?_⟩
  intro i z γ hg h1
  rw [group_sum _ (fun _ _ => rfl),sumA_add_sumM]
  have he : sumA (raw h R 0 rows) 0 i z=Table.direction i*rowDetails h R 0 (rows i) z := by
    rw [sumA,raw_alt,Table.raw_reconstruct]; simp
  have e := err_add (ha i z γ hg h1) (hc z γ hg h1)
  rw [he] at e
  convert e using 2 <;> ring

end CW2.GroupTable
