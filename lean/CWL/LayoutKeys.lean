import CWL.JointCuts
import Mathlib.Data.Finset.Sort

/-! A rank determined by a fixed geometric history need not be specified in
advance as a permutation. It is enough to give a fixed order key, injective on
each support, which orders the distinct retained coordinates there. -/
noncomputable section
open Function
namespace CWL
open Geometry

private theorem enumerate_keys {I : Type} [Fintype I] {T : ℕ} (g : I → Fin T)
    (key : I → ℕ) (h : ∀ i j, g i = g j → key i = key j → i=j) (l : Fin T) :
    ∃ e : Fin (Fintype.card {i // g i = l}) ≃ {i // g i = l},
      StrictMono (fun t => key (e t).val) := by
  classical
  letI : LinearOrder {i // g i = l} :=
    LinearOrder.lift' (fun i => key i.val) (fun i j eq =>
      Subtype.ext (h i.val j.val (i.property.trans j.property.symm) eq))
  let e := Fintype.orderIsoFinOfCardEq {i // g i = l} rfl
  exact ⟨e.toEquiv, fun a b hab => e.strictMono hab⟩

theorem two_gates_from_keys {A I : Type} [Fintype I] {T K : ℕ} (hK : Fintype.card I ≤ K)
    (g : I → Fin T) (key : I → ℕ)
    (hi : ∀ i j, g i = g j → key i = key j → i=j)
    (pos : A → I → ℝ)
    (order : ∀ a i j, g i = g j → key i < key j → pos a i < pos a j)
    (slope bias : A → Fin T → Fin 2 → ℝ) :
    Codes (fun a => fun i : I => fun v : Fin 2 => gateSign (slope a (g i) v*pos a i+bias a (g i) v))
      ((4*(K+1))^(2*T)) := by
  classical
  choose e he using enumerate_keys g key hi
  let layout : CutLayout I T K :=
    { count := fun l => Fintype.card {i // g i = l}
      le_count := fun l => (Fintype.card_subtype_le _).trans hK
      group := g
      rank := fun i => (e (g i)).symm ⟨i,rfl⟩ }
  let x (a : A) (l : Fin T) (z : Fin (layout.count l)) := pos a (e l z).val
  have sorted (a l) : StrictMono (x a l) := by
    intro b c hbc
    exact order a _ _ ((e l b).property.trans (e l c).property.symm) (he l hbc)
  have hcodes := ranked_two_gates layout x sorted slope bias
  simpa [layout,x] using hcodes

/-- An integer lexicographic key: a strictly earlier edge always precedes
every point of a strictly later edge, independent of edge orientation. -/
def edgeKey (K e localRank : ℕ) := e*(K+1)+localRank

theorem edgeKey_lt {K e f i j : ℕ} (he : e < f) (hi : i ≤ K) :
    edgeKey K e i < edgeKey K f j := by
  have hh := Nat.mul_le_mul_right (K+1) (Nat.succ_le_of_lt he)
  unfold edgeKey
  rw [Nat.succ_mul] at hh
  omega

theorem edgeKey_same {K e i j : ℕ} : edgeKey K e i < edgeKey K e j ↔ i < j := by
  simp [edgeKey]

/-- An edge-wise lift of the sorted-line hypothesis. Within one maximal
edge the retained traversal follows input order up to a fixed reversal.
Distinct open edges on the same support are ordered by their coordinate intervals.
These two local facts suffice even when the curve visits a support repeatedly. -/
theorem two_gates_from_edges {A I : Type} [Fintype I] {T K : ℕ}
    (pid : I → Fin K) (inj : Function.Injective pid)
    (g : I → Fin T) (edge : I → ℕ) (forward : Fin T → ℕ → Bool)
    (pos : A → I → ℝ)
    (different : ∀ a i j, g i = g j → edge i < edge j → pos a i < pos a j)
    (same : ∀ a i j, g i = g j → edge i = edge j → pid i < pid j →
      if forward (g i) (edge i) then pos a i < pos a j else pos a j < pos a i)
    (slope bias : A → Fin T → Fin 2 → ℝ) :
    Codes (fun a => fun i : I => fun v : Fin 2 =>
      gateSign (slope a (g i) v*pos a i+bias a (g i) v))
      ((4*(K+1))^(2*T)) := by
  classical
  let rk (i : I) := if forward (g i) (edge i) then (pid i).val else K-1-(pid i).val
  let key (i : I) := edgeKey K (edge i) (rk i)
  have small (i : I) : rk i ≤ K := by
    have := (pid i).isLt
    unfold rk; split <;> omega
  have increasing {i j : I} (e : edge i < edge j) : key i < key j :=
    edgeKey_lt e (small _)
  have once (i j : I) (hg : g i=g j) (hk : key i=key j) : i=j := by
    rcases lt_trichotomy (edge i) (edge j) with h|h|h
    · exact ((ne_of_lt (increasing h)) hk).elim
    · apply inj; apply Fin.ext
      have hh : rk i=rk j := Nat.add_left_cancel (show edge j*(K+1)+rk i=edge j*(K+1)+rk j by
        simpa [key,edgeKey,h] using hk)
      simp only [rk,hg,h] at hh
      have := (pid i).isLt; have := (pid j).isLt
      split at hh <;> omega
    · exact ((ne_of_lt (increasing h)) hk.symm).elim
  apply two_gates_from_keys (by simpa using Fintype.card_le_of_injective pid inj) g key once pos
  intro a i j hg hk
  rcases lt_trichotomy (edge i) (edge j) with h|h|h
  · exact different a i j hg h
  · have hh : rk i < rk j := (edgeKey_same).1 (show edgeKey K (edge j) (rk i) < edgeKey K (edge j) (rk j) by
        simpa only [key,h] using hk)
    simp only [rk,hg,h] at hh
    cases hdir : forward (g j) (edge j) with
    | true =>
      simp [hdir] at hh
      simpa [hg,h,hdir] using same a i j hg h hh
    | false =>
      simp [hdir] at hh
      have := (pid i).isLt; have := (pid j).isLt
      have rev : pid j < pid i := by change (pid j).val < (pid i).val; omega
      simpa [hdir] using same a j i hg.symm h.symm rev
  · exact (lt_asymm hk (increasing h)).elim

end CWL
