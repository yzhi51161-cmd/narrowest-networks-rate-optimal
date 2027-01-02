import CW3.ScanError
import CW3.BitTable

noncomputable section
namespace CW3.DM
open Set

theorem sum_locations_aux (m k : ℕ) :
    ((List.range k).map (fun i : ℕ => ((i:ℝ)+1)/m)).sum = (k:ℝ)*(k+1)/(2*m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_add,Nat.cast_one]
    ring

theorem sum_antipodes (l : List ℝ) :
    (l.map (fun v => 1-v)).sum = (l.length:ℝ)-l.sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp [ih]; ring

theorem packet_cap (l : List ℝ) (p : ℝ) :
    capSum p (l.flatMap packet) = 5*(l.map (fun v => cap v p)).sum := by
  induction l with
  | nil => simp [capSum]
  | cons v l ih =>
    change |(-1:ℝ)| *cap v p+(|3| *cap v p+(|1| *cap v p+capSum p (l.flatMap packet))) = _
    rw [ih]; simp [List.map_cons,List.sum_cons]; ring

/-- The sum for the actual three-bit rows, not an asymptotic estimate. -/
theorem row_cap (m : ℕ) (hm : 1 ≤ m) (p : ℝ) :
    capSum p (rowOps m) = (5*((m:ℝ)-1)/2) * min |p| |1-p| := by
  rw [rowOps,packet_cap]
  have hR : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hs : (locations m).sum = ((m:ℝ)-1)/2 := by
    rw [locations,sum_locations_aux,Nat.cast_sub hm,Nat.cast_one]
    field_simp; ring
  have ha : ((locations m).map (fun v=>1-v)).sum = ((m:ℝ)-1)/2 := by
    rw [sum_antipodes,hs]; simp only [locations,List.length_map,List.length_range,Nat.cast_sub hm,
      Nat.cast_one]; ring
  have hl (xs : List ℝ) (f : ℝ → ℝ) (A : ℝ) :
      (xs.map (fun v => f v*A)).sum = (xs.map f).sum*A := by
    induction xs with
    | nil => simp
    | cons v xs ih => simp [ih,add_mul]
  by_cases hp : p ≤ 1/2
  · have hb : |p| ≤ |1-p| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ 1-p)]; exact abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [cap,if_pos hp,min_eq_left hb]
    rw [hl,ha]; ring
  · have hb : |1-p| ≤ |p| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ p)]; exact abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [cap,if_neg hp,min_eq_right hb]
    have h := hl (locations m) id |1-p|
    simp only [id_eq,List.map_id] at h
    rw [h,hs]; ring

theorem transition_mass (m : ℕ) (hm : 1 ≤ m) (c p z : ℝ) :
    6*|scan c p (rowOps m) z - CW4.tent^[(rowOps m).length] z| ≤
      |c| *(5*((m:ℝ)-1)/2)*min |p| |1-p| := by
  have h := scan_stability_same (rowOps m) c p z (rowOps_valid hm)
  rw [row_cap m hm] at h
  rwa [mul_assoc]

end CW3.DM
