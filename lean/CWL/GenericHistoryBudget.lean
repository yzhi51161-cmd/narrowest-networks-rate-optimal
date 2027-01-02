import CWL.CapacityBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Uniform finite history bound, proved generically to avoid repeated
elaboration of the large geometric query type. -/
noncomputable section
open scoped BigOperators
namespace CWL.Geometry
open Finset MvPolynomial

def conditionedSigns {E I P : Type} [Fintype E] [Fintype I]
    (q : E → I → MvPolynomial P ℝ) : Finset (E × (I → Bool)) := by
  classical
  exact univ.biUnion (fun e => (CWL.signSet (q e)).image (fun v => (e,v)))

theorem conditionedSigns_mem {E I P : Type} [Fintype E] [Fintype I]
    (q : E → I → MvPolynomial P ℝ) (e : E) (w : P → ℝ) :
    (e,CWL.signs (q e) w) ∈ conditionedSigns q := by
  classical
  exact mem_biUnion.mpr ⟨e,mem_univ _,mem_image.mpr ⟨_,CWL.signs_mem ..,rfl⟩⟩

theorem conditionedSigns_budget (hw : CWL.WarrenBound) :
    ∃ G : ℕ, ∀ (M K L : ℕ) (E I P : Type) [Fintype E] [Fintype I] [Fintype P],
      0<M → L≤M^4 →
      Fintype.card E ≤ 2^(4*L) →
      0<Fintype.card I → Fintype.card I ≤ 131072*(L+2)^5 →
      0<Fintype.card P → Fintype.card P ≤ 6*(L+1) →
      ∀ (q : E → I → MvPolynomial P ℝ), (∀ e i, (q e i).totalDegree ≤ 12*L+16) →
      (conditionedSigns q).card ≤ (K+M^4+2)^(G*M^4) := by
  classical
  obtain ⟨C,hC,war⟩ := hw
  let G := 4+12*C*(C+27)
  refine ⟨G,?_⟩
  intro M K L E I P _ _ _ hM hL hE hIpos hIc hPpos hPc q hd
  let B := K+M^4+2
  let D := 12*L+16
  have hB : 2≤B := by dsimp [B]; omega
  have hBpos : 0<B := by omega
  have hM4 : 0<M^4 := Nat.pow_pos hM
  have hLB : L+2 ≤ B := by dsimp [B]; omega
  have hconst : C ≤ B^C := (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hB C)
  have h16 : 16 ≤ B^4 := Nat.pow_le_pow_left hB 4
  have h131 : 131072 ≤ B^17 := Nat.pow_le_pow_left hB 17
  have hD : D ≤ B^5 := by
    calc
      _ ≤ 16*(L+2) := by dsimp [D]; omega
      _ ≤ B^4*B := Nat.mul_le_mul h16 hLB
      _ = _ := by ring
  have hI : Fintype.card I ≤ B^22 := by
    calc
      _ ≤ 131072*(L+2)^5 := hIc
      _ ≤ B^17*B^5 := Nat.mul_le_mul h131 (Nat.pow_le_pow_left hLB _)
      _ = _ := by rw [← pow_add]
  have hbase : C*Fintype.card I*D ≤ B^(C+27) := by
    calc
      _ ≤ (B^C*B^22)*B^5 := Nat.mul_le_mul (Nat.mul_le_mul hconst hI) hD
      _ = _ := by simp only [← pow_add]
  have hExp : (C+27)*(C*Fintype.card P) ≤ (12*C*(C+27))*M^4 := by
    have hP : Fintype.card P ≤ 12*M^4 :=
      hPc.trans ((Nat.mul_le_mul_left 6 (show L+1 ≤ 2*M^4 by omega)).trans (by ring_nf; exact le_rfl))
    have hh := Nat.mul_le_mul_left ((C+27)*C) hP
    nlinarith only [hh]
  have hone (e : E) : (CWL.signSet (q e)).card ≤ B^((12*C*(C+27))*M^4) := by
    have h := war P I hPpos hIpos D (by dsimp [D]; omega) (q e) (hd e)
    apply h.trans ((Nat.pow_le_pow_left hbase _).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hBpos hExp
  have hmask : Fintype.card E ≤ B^(4*M^4) := hE.trans
    ((Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right hBpos (Nat.mul_le_mul_left _ hL)))
  calc
    _ ≤ ∑ e : E, ((CWL.signSet (q e)).image (fun v => (e,v))).card := card_biUnion_le
    _ ≤ ∑ _e : E, B^((12*C*(C+27))*M^4) := sum_le_sum fun e _ =>
      card_image_le.trans (hone e)
    _ = Fintype.card E*B^((12*C*(C+27))*M^4) := by simp
    _ ≤ B^(4*M^4)*B^((12*C*(C+27))*M^4) := Nat.mul_le_mul_right _ hmask
    _ = _ := by rw [← pow_add]; congr 1; dsimp [G]; ring

#print axioms conditionedSigns_budget
end CWL.Geometry
