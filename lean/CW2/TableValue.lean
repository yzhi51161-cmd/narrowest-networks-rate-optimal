import CW2.Table
import CW2.RowDetails
import CW2.Teeth

noncomputable section
namespace CW2

def CellPass.value (p : CellPass) (i : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range p.blocks, p.amp*p.sign i j *
    (tooth (edge p.scale j+p.offset) p.scale (z+p.scale/2) -
     tooth (edge p.scale j+p.offset) p.scale (z-p.scale/2))

namespace Table
open Dyadic

theorem norm_tooth (c z : ℝ) {a : ℝ} (ha : 0<a) :
    tooth c a z = hat ((z-c)/a) := by
  rw [tooth,hat,abs_div,abs_of_pos ha,max_comm]

theorem shiftL (z : ℝ) (k : ℕ) {a : ℝ} (ha : 0<a) :
    tooth (edge a k+3*a/2) a (z+a/2)-tooth (edge a k+3*a/2) a (z-a/2)
      = psiL (z/a-4*k) := by
  rw [norm_tooth _ _ ha,norm_tooth _ _ ha,psiL]
  unfold edge
  congr 1 <;> congr 1 <;> field_simp <;> ring

theorem shiftR (z : ℝ) (k : ℕ) {a : ℝ} (ha : 0<a) :
    tooth (edge a k+5*a/2) a (z+a/2)-tooth (edge a k+5*a/2) a (z-a/2)
      = psiR (z/a-4*k) := by
  rw [norm_tooth _ _ ha,norm_tooth _ _ ha,psiR]
  unfold edge
  congr 1 <;> congr 1 <;> field_simp <;> ring

theorem pair_value (h z : ℝ) (r m j i : ℕ) (rows : ℕ→ℕ→ℝ) :
    (pass h r m j rows false).value i z + (pass h r m j rows true).value i z =
      direction i * (radius h r / 2^(j+1)) *
        planeSum m (fun k => polarity (residue (radius h r) (cL (rows i) k) j))
                   (fun k => polarity (residue (radius h r) (cR (rows i) k) j)) (z/2^r) := by
  have h₂ : 0<(2:ℝ)^r := by positivity
  simp only [CellPass.value,CellPass.sign,pass,Bool.false_eq_true,if_false,if_true,
    digit_sign,shiftL z _ h₂,shiftR z _ h₂,planeSum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _; ring

def total (l : List CellPass) (i : ℕ) (z : ℝ) := (l.map (fun p => p.value i z)).sum

@[simp] theorem total_append (l t : List CellPass) (i : ℕ) (z : ℝ) :
    total (l++t) i z=total l i z+total t i z := by simp [total,List.sum_append]

@[simp] theorem total_index (n : ℕ) (l : List CellPass) (i : ℕ) (z : ℝ) :
    total (indexFrom n l) i z = total l i z := by
  induction l generalizing n with
  | nil => rfl
  | cons p ps ih =>
    change p.value i z + total (indexFrom (n+p.blocks) ps) i z = p.value i z + total ps i z
    rw [ih]

theorem level_total (h z : ℝ) (r m b i : ℕ) (rows : ℕ→ℕ→ℝ) :
    total (level h r m rows b) i z = direction i *
      ∑ j ∈ Finset.range b, (radius h r / 2^(j+1)) *
        planeSum m (fun k => polarity (residue (radius h r) (cL (rows i) k) j))
                   (fun k => polarity (residue (radius h r) (cR (rows i) k) j)) (z/2^r) := by
  induction b with
  | zero => simp [level,total]
  | succ j ih =>
    rw [level,total_append,ih,Finset.sum_range_succ,mul_add]
    congr 1
    change (pass h r m j rows false).value i z + ((pass h r m j rows true).value i z + 0) = _
    rw [add_zero,pair_value]; ring

theorem raw_reconstruct (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) (i : ℕ) (z : ℝ) :
    total (raw h R r rows) i z = direction i * rowDetails h R r (rows i) (z/2^r) := by
  induction R generalizing r rows with
  | zero => simp [raw,level_total,rowDetails,bitPlanes]
  | succ R ih =>
    have he : z/(2:ℝ)^(r+1) = z/2^r/2 := by rw [pow_succ,div_mul_eq_div_div]
    rw [raw,total_append,ih,level_total,rowDetails,he,mul_add]
    rfl

theorem reconstruct (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) (i : ℕ) (z : ℝ) :
    ((build h R r rows).map (fun p => p.value i z)).sum =
      direction i * rowDetails h R r (rows i) (z/2^r) := by
  change total (indexFrom _ _) i z = _
  rw [total_index,raw_reconstruct]
end Table
end CW2
