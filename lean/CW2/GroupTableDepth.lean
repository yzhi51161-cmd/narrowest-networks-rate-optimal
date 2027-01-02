import CW2.GroupTableCore
import CW2.GroupDepthList

noncomputable section
namespace CW2.GroupTable
open CW2.GroupDepth
open Dyadic

theorem level_weight (h : ℝ) (r m j : ℕ) (rows : ℕ→ℕ→ℝ) :
    (Table.level h r m rows j).map weight = List.replicate (2*j) (m,m.log2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Table.level,List.map_append,ih,List.map_cons,List.map_nil,weight,Table.pass]
    rw [show [(m,m.log2),(m,m.log2)] = List.replicate 2 (m,m.log2) by rfl]
    rw [List.replicate_append_replicate,show 2*j+2=2*(j+1) by omega]

theorem raw_weight (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) :
    ((Table.raw h R r rows).map weight).reverse = weightsFrom r R := by
  induction R generalizing r rows with
  | zero =>
    rw [Table.raw,level_weight,weightsFrom,List.reverse_replicate]
    simp [Depth.planes,nbits] <;> decide
  | succ R ih =>
    rw [Table.raw,List.map_append,List.reverse_append,level_weight,List.reverse_replicate,ih,weightsFrom]
    simp [Depth.planes,nbits,Nat.log2_two_pow]

theorem groupRaw_weight (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) (g : ℕ) :
    (groupRaw h R 0 rows g).map weight = groupWeights R g := by
  rw [groupRaw,List.map_reverse,deal_map,List.map_reverse,raw_project weight (fun _ _=>rfl),raw_weight,←weights_eq]
  rfl

theorem group_weight (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) (g : ℕ) :
    (group h R 0 rows g).map weight = groupWeights R g := by
  rw [group,index_project weight (fun _ _=>rfl),groupRaw_weight]

def passCharge (s : ℕ) (p : CellPass) : ℕ :=
  4*p.wordLength s + 4*(p.blocks-1) + min (6*p.blocks) (2*p.blocks.log2+6)

theorem index_charge (s pre : ℕ) (ps : List CellPass) :
    ((Table.indexFrom pre ps).map (passCharge s)).sum =
      groupScan s pre (ps.map weight) := by
  induction ps generalizing pre with
  | nil => rfl
  | cons p ps ih =>
    simp only [Table.indexFrom,List.map_cons,List.sum_cons,ih,passCharge,groupScan,CellPass.wordLength,weight]
    ring

theorem groupCharge_eq (h : ℝ) (R s : ℕ) (rows : ℕ→ℕ→ℝ) (g : ℕ) :
    ((group h R 0 rows g).map (passCharge s)).sum = groupScan s 0 (groupWeights R g) := by
  rw [group,index_charge,groupRaw_weight]

theorem table_budget (h : ℝ) (R s : ℕ) (rows : ℕ→ℕ→ℝ) (hs : s≤R+6) :
    ((List.range 7).map fun g => ((group h R 0 rows g).map (passCharge s)).sum).sum+
      28*(2^R-1)+12*2^R≤764*2^R := by
  simpa only [groupCharge_eq,groupActual] using groupActual_le s R hs

end CW2.GroupTable
