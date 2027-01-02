import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum

/-! Exact packing of binary words with exceptional coordinates on selectable finite grids. -/
noncomputable section
open Finset
open scoped BigOperators

namespace CWL.BPack

abbrev Word (K : ℕ) := Fin K → Bool

/-- Restore both the unconstrained bits and the observed bits to their original coordinates. -/
def restore {K : ℕ} (s : Finset (Fin K)) (v : (↑sᶜ → Bool) × (↑s → Bool)) : Word K :=
  fun i => if hi : i ∈ s then v.2 ⟨i,hi⟩ else v.1 ⟨i, mem_compl.mpr hi⟩

def extensions {K : ℕ} (s : Finset (Fin K)) (seen : Finset (↑sᶜ → Bool)) : Finset (Word K) :=
  (seen ×ˢ (univ : Finset (↑s → Bool))).image (restore s)

theorem mem_extensions {K : ℕ} (w : Word K) (s : Finset (Fin K))
    (seen : Finset (↑sᶜ → Bool)) (h : (fun i : ↑sᶜ => w i) ∈ seen) : w ∈ extensions s seen := by
  classical
  apply mem_image.mpr
  refine ⟨⟨_, fun i : ↑s => w i⟩, mem_product.mpr ⟨h, mem_univ _⟩, ?_⟩
  funext i
  by_cases hi : i ∈ s <;> simp [restore, hi]

theorem card_extensions_le {K : ℕ} (s : Finset (Fin K)) (seen : Finset (↑sᶜ → Bool)) :
    (extensions s seen).card ≤ seen.card * 2^s.card := by
  classical
  calc
    _ ≤ (seen ×ˢ (univ : Finset (↑s → Bool))).card := card_image_le
    _ = _ := by simp

/-- The choices of offset, discarded subset, and its arbitrary bits are charged separately.
The viable patterns need not admit any extension to a common network. -/
theorem masked_pattern_count (K D t T : ℕ)
    (seen : Fin D → (s : Finset (Fin K)) → Finset (↑sᶜ → Bool))
    (ht : ∀ r s, s.card ≤ t → (seen r s).card ≤ T)
    (hcover : ∀ w : Word K, ∃ (r : Fin D) (s : Finset (Fin K)), s.card ≤ t ∧
      (fun i : ↑sᶜ => w i) ∈ seen r s) :
    2^K ≤ D * T * ∑ j ∈ range (t+1), K.choose j * 2^j := by
  classical
  let sets (j : ℕ) : Finset (Finset (Fin K)) := univ.powersetCard j
  let answers (r : Fin D) (j : ℕ) := (sets j).biUnion (fun s => extensions s (seen r s))
  let offset (r : Fin D) := (range (t+1)).biUnion (answers r)
  have hs : univ ⊆ univ.biUnion offset := by
    intro w _
    obtain ⟨r,s,hst,hw⟩ := hcover w
    exact mem_biUnion.mpr ⟨r, mem_univ _, mem_biUnion.mpr ⟨s.card, mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩, mem_extensions w s _ hw⟩⟩⟩
  have hlevel (r : Fin D) (j : ℕ) (hj : j ∈ range (t+1)) :
      (answers r j).card ≤ K.choose j * (T * 2^j) := by
    calc
      _ ≤ ∑ s ∈ sets j, (extensions s (seen r s)).card := card_biUnion_le
      _ ≤ ∑ _s ∈ sets j, T * 2^j := by
        refine Finset.sum_le_sum fun s h => ?_
        have hsize : s.card = j := (mem_powersetCard.mp h).2
        have hst : s.card ≤ t := by have := mem_range.mp hj; omega
        simpa [hsize] using (card_extensions_le s (seen r s)).trans
            (Nat.mul_le_mul_right _ (ht r s hst))
      _ = _ := by simp [sets, card_powersetCard]
  have hoff (r : Fin D) : (offset r).card ≤ T * ∑ j ∈ range (t+1), K.choose j * 2^j := by
    calc
      _ ≤ ∑ j ∈ range (t+1), (answers r j).card := card_biUnion_le
      _ ≤ ∑ j ∈ range (t+1), K.choose j * (T * 2^j) := sum_le_sum (hlevel r)
      _ = _ := by rw [Finset.mul_sum]; congr 1; ext j; ac_rfl
  calc
    2^K = (univ : Finset (Word K)).card := by simp [Word]
    _ ≤ (univ.biUnion offset).card := card_le_card hs
    _ ≤ ∑ r, (offset r).card := card_biUnion_le
    _ ≤ ∑ _r : Fin D, T * ∑ j ∈ range (t+1), K.choose j * 2^j := sum_le_sum fun r _ => hoff r
    _ = _ := by simp [Nat.mul_assoc]

/-- Equivalent offset pigeonhole in the multiplicative, denominator-free form. -/
theorem common_offset (K D : ℕ) (hD : 0 < D) (f : Word K → Fin D) :
    ∃ r : Fin D, 2^K ≤ D * (univ.filter (fun w => f w = r)).card := by
  classical
  let v (r : Fin D) := (univ.filter (fun w => f w = r)).card
  letI : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (univ : Finset (Fin D)) v univ_nonempty
  refine ⟨r, ?_⟩
  calc
    2^K = (univ : Finset (Word K)).card := by simp [Word]
    _ = ∑ r, v r := Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _r : Fin D, v r := sum_le_sum hr
    _ = _ := by simp [v]

/-- A purely integral form of the exponential-moment bound for discarded coordinates. -/
theorem weighted_ball (K t q : ℕ) (ht : t ≤ K) (hq : 0 < q) :
    q^(K-t) * (∑ j ∈ range (t+1), K.choose j * 2^j) ≤ (2+q)^K := by
  rw [Finset.mul_sum, add_pow]
  calc
    _ ≤ ∑ j ∈ range (t+1), (2^j * q^(K-j) * K.choose j) := by
      refine sum_le_sum fun j hj => ?_
      have hjt : j ≤ t := by have := mem_range.mp hj; omega
      have hpow := Nat.pow_le_pow_right hq (show K-t ≤ K-j by omega)
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul_right (K.choose j * 2^j) hpow
    _ ≤ _ := by
      simpa using (sum_le_sum_of_subset (f := fun j => 2^j * q^(K-j) * K.choose j)
        (range_mono (Nat.succ_le_succ ht)))

/-- When at most one sixteenth of a block is removed, all choices of their
positions and signs together cost no more than one half of the information bits. -/
theorem ball_le_half (m t : ℕ) (ht : t ≤ m) :
    (∑ j ∈ range (t+1), (16*m).choose j * 2^j) ≤ 2^(8*m) := by
  let S := ∑ j ∈ range (t+1), (16*m).choose j * 2^j
  have h := weighted_ball (16*m) t 16 (by omega) (by decide)
  change 16^(16*m-t) * S ≤ 18^(16*m) at h
  have hz : 16^(15*m) ≤ 16^(16*m-t) := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : 18^(16*m) ≤ 16^(15*m)*2^(8*m) := by
    calc
      _ = (18^16)^m := pow_mul _ _ _
      _ ≤ (16^15 * 2^8)^m := Nat.pow_le_pow_left (by decide) _
      _ = _ := by simp only [Nat.mul_pow, ← pow_mul]
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right S hz).trans (h.trans hu))
    (Nat.pow_pos (by decide))

/-- Exact obstruction: if the grids and observed label classes together cost
strictly less than half the bits, at least one word has no realization. -/
theorem exists_uncovered (m D t T : ℕ) (ht : t ≤ m) (hDT : D*T < 2^(8*m))
    (seen : Fin D → (s : Finset (Fin (16*m))) → Finset (↑sᶜ → Bool))
    (hseen : ∀ r s, s.card ≤ t → (seen r s).card ≤ T) :
    ∃ w : Word (16*m), ∀ (r : Fin D) (s : Finset (Fin (16*m))), s.card ≤ t →
      (fun i : ↑sᶜ => w i) ∉ seen r s := by
  classical
  by_contra! h
  have hc := masked_pattern_count (16*m) D t T seen hseen h
  have he := hc.trans (Nat.mul_le_mul_left (D*T) (ball_le_half m t ht))
  have hx := he.trans_lt (Nat.mul_lt_mul_of_pos_right hDT (Nat.two_pow_pos (8*m)))
  rw [← Nat.pow_add, show 8*m + 8*m = 16*m by omega] at hx
  exact (Nat.lt_irrefl _) hx

#print axioms masked_pattern_count
#print axioms common_offset
#print axioms exists_uncovered
end CWL.BPack
