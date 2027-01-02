import CWL.Branch
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
import CWL.Arithmetic

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace CWL

/-- All binary weak-sign vectors attained by the polynomial list. -/
def signs {P I : Type} (q : I → MvPolynomial P ℝ) (w : P → ℝ) : I → Bool :=
  fun i => bit (eval w (q i))

def signSet {P I : Type} [Fintype I] (q : I → MvPolynomial P ℝ) : Finset (I → Bool) := by
  classical exact Finset.univ.filter (fun s => ∃ w, signs q w = s)

theorem signs_mem {P I : Type} [Fintype I] (q : I → MvPolynomial P ℝ) (w : P → ℝ) :
    signs q w ∈ signSet q := by classical simp [signSet]

/-- Polynomial sign-condition inequality only. Binary weak signs can also be reduced
to the strict-sign version by a common positive perturbation at finitely many witnesses. -/
def WarrenBound : Prop := ∃ C : ℕ, 0 < C ∧
  ∀ (P I : Type) [Fintype P] [Fintype I], 0 < Fintype.card P → 0 < Fintype.card I →
  ∀ D : ℕ, 0 < D → ∀ q : I → MvPolynomial P ℝ,
    (∀ i, (q i).totalDegree ≤ D) →
    (signSet q).card ≤ (C * Fintype.card I * D)^(C * Fintype.card P)

abbrev ProbeIndex (N L K : ℕ) := Fin K × Fin (L+1) × Fin N × Mask N L

def probes {N L K} (α : ℝ) (x : Fin K → ℝ) (i : ProbeIndex N L K) : Poly N L :=
  probe α i.2.2.2 (fun _ => x i.1) i.2.1.val i.2.2.1

theorem missing_label (hw : WarrenBound) (N : ℕ) (hN : 1 ≤ N) :
    ∃ D : ℕ, 0 < D ∧ ∀ (α : ℝ), α ≤ 1 → ∀ (L : ℕ), 1 ≤ L →
      ∀ (x : Fin (D*L^2) → ℝ), ∃ σ : Fin (D*L^2) → Bool,
      ∀ d : Fin (L+1), ∀ w : Coord N L → ℝ,
      ∃ i, bit (affineStep (weights w d.val) (run α (weights w) (fun _ => x i) d.val) (Fin.castLE hN (0 : Fin 1))) ≠ σ i := by
  classical
  obtain ⟨C,hC,war⟩ := hw
  obtain ⟨D,hD,arith⟩ := warren_arch_count_lt C N
  refine ⟨D,hD,fun α ha L hL x => ?_⟩
  let K := D*L^2
  let q := probes (N:=N) (L:=L) α x
  have cP : Fintype.card (Coord N L) = (L+1)*N*(N+1) := by
    simp [Coord, Nat.mul_assoc]
  have cI : Fintype.card (ProbeIndex N L K) = K*(L+1)*N*2^(L*N) := by
    simp [ProbeIndex,Mask, ← pow_mul, Nat.mul_assoc, Nat.mul_comm N L]
  have bound := war (Coord N L) (ProbeIndex N L K)
    (by rw [cP]; positivity) (by rw [cI]; dsimp [K]; positivity)
    (L+1) (by omega) q (fun i => (probe_degree ..).trans (by have := i.2.1.isLt; omega))
  rw [cP,cI] at bound
  by_contra! h
  choose depth par hlabel using h
  let g : (Fin K → Bool) → Fin (L+1) × ↥(signSet q) :=
    fun s => (depth s,⟨signs q (par s),signs_mem ..⟩)
  have inject : Function.Injective g := by
    intro s t e
    have ed : (depth s).val = (depth t).val := congrArg (fun v => v.1.val) e
    have es : signs q (par s) = signs q (par t) := congrArg (fun v => v.2.val) e
    funext i
    rw [← hlabel s i, ← hlabel t i, ← ed]
    apply trace_determines α ha
    · intro B k hk j
      exact congrFun es (i,⟨k,by omega⟩,j,B)
    · exact Nat.le_of_lt_succ (depth s).isLt
  have hc := Fintype.card_le_of_injective _ inject
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_coe] at hc
  have contra := hc.trans (Nat.mul_le_mul_left (L+1) bound)
  exact (Nat.not_le_of_gt (arith L hL)) contra

end CWL
