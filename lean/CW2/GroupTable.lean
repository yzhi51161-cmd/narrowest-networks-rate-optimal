import CW2.GroupTableCore
import CW2.TableValue
import CW2.GroupDepthList
import CW2.PeriodicCombCore

noncomputable section
namespace CW2.GroupTable
open Dyadic

theorem level_reverse_weights (h : ℝ) (r k b : ℕ) (rows : ℕ→ℕ→ℝ) :
    ((level h r (2^k) rows b).map weight).reverse=List.replicate (2*b) (2^k,k) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [level,List.map_append,List.reverse_append,ih]
    rw [show 2*(b+1)=2+(2*b) by omega,List.replicate_add]
    simp [weight,pass,Table.pass,Nat.log2_two_pow]

theorem raw_reverse_weights (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) :
    ((raw h R r rows).map weight).reverse=GroupDepth.weightsFrom r R := by
  induction R generalizing r rows with
  | zero =>
    exact level_reverse_weights h r 0 (nbits r) rows
  | succ R ih =>
    rw [raw,List.map_append,List.reverse_append,ih,GroupDepth.weightsFrom,level_reverse_weights]
    rfl

theorem group_weights (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) (g : ℕ) :
    (group h R 0 rows g).map weight=GroupDepth.groupWeights R g := by
  rw [group,index_project weight (fun _ _ => rfl),groupRaw,List.map_reverse,deal_map,
    List.map_reverse,raw_reverse_weights,←GroupDepth.weights_eq]
  rfl

def altValue (p : CellPass) (γ : ℝ) (i : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range p.blocks, p.amp*p.sign i j*altSign j*
    (tooth (edge p.scale j+altOff p.scale p.offset j) (p.scale-γ) (z+p.scale/2) -
     tooth (edge p.scale j+altOff p.scale p.offset j) (p.scale-γ) (z-p.scale/2))

theorem pair_alt (h z : ℝ) (r m j i : ℕ) (rows : ℕ→ℕ→ℝ) :
    altValue (pass h r m j rows false) 0 i z + altValue (pass h r m j rows true) 0 i z =
    (Table.pass h r m j rows false).value i z + (Table.pass h r m j rows true).value i z := by
  let L := Table.pass h r m j rows false
  let R := Table.pass h r m j rows true
  simp only [altValue, CellPass.value,pass,CellPass.sign,Table.pass,Bool.false_eq_true,
    if_false,if_true,Bool.not_true,Bool.not_false,sub_zero]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k%2=0
  · simp [altOff,altSign,hk]
  · simp only [hk,if_false,altOff,altSign]
    rw [show 4*(2:ℝ)^r-3*2^r/2=5*2^r/2 by ring,
      show 4*(2:ℝ)^r-5*2^r/2=3*2^r/2 by ring]
    cases hl : Table.digit i (residue (radius h r) (cL (rows i) k) j) <;>
      cases hr : Table.digit i (residue (radius h r) (cR (rows i) k) j) <;>
      simp [hl,hr] <;> ring

theorem level_alt (h z : ℝ) (r m b i : ℕ) (rows : ℕ→ℕ→ℝ) :
    ((level h r m rows b).map (fun p=>altValue p 0 i z)).sum =
    Table.total (Table.level h r m rows b) i z := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [level,Table.level,Table.total_append,List.map_append,List.sum_append,ih]
    congr 1
    simpa [Table.total] using pair_alt h z r m b i rows

theorem raw_alt (h z : ℝ) (R r i : ℕ) (rows : ℕ→ℕ→ℝ) :
    ((raw h R r rows).map (fun p=>altValue p 0 i z)).sum =
    Table.total (Table.raw h R r rows) i z := by
  induction R generalizing r rows with
  | zero => exact level_alt h z r 1 _ i rows
  | succ R ih =>
    rw [raw,Table.raw,Table.total_append,List.map_append,List.sum_append,ih,level_alt]

theorem reconstruct (h : ℝ) (R : ℕ) (rows : ℕ→ℕ→ℝ) (i : ℕ) (z : ℝ) :
    ∑ g ∈ Finset.range 7, ((group h R 0 rows g).map (fun p=>altValue p 0 i z)).sum =
    Table.direction i * rowDetails h R 0 (rows i) z := by
  rw [group_sum (fun p=>altValue p 0 i z) (fun _ _=>rfl),raw_alt,Table.raw_reconstruct]
  simp

end CW2.GroupTable
