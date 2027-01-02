import Mathlib

/-! Deterministic finite avoidance of a bounded list of short intervals. -/
noncomputable section
open scoped BigOperators
open Finset
namespace CWL

/-- A finite set of distinct integer lattice sites in a real interval. -/
theorem grid_card_le_span (s : Finset ℕ) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ t ∈ s, a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b) :
    (s.card : ℝ) ≤ 1 + (b-a) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  have hmin := h (s.min' hs) (s.min'_mem hs)
  have hmax := h (s.max' hs) (s.max'_mem hs)
  have hmm := s.min'_le (s.max' hs) (s.max'_mem hs)
  have hc : s.card ≤ (s.max' hs + 1) - s.min' hs := by
    rw [← Nat.card_Icc]
    exact Finset.card_le_card (fun t ht =>
      Finset.mem_Icc.2 ⟨s.min'_le t ht,s.le_max' t ht⟩)
  have hc' : s.card + s.min' hs ≤ s.max' hs + 1 := by omega
  have hcR : (s.card : ℝ) + (s.min' hs : ℝ) ≤ (s.max' hs : ℝ)+1 := by
    exact_mod_cast hc'
  linarith

/-- Integer-coded samples, rescaled to any real spacing and translated. -/
theorem grid_interval_hits {ι : Type*} [Fintype ι] (code : ι ↪ ℕ)
    (s c a b : ℝ) (hs : 0 < s) (hab : a ≤ b) :
    ((Finset.univ.filter (fun i : ι => (code i + c) / s ∈ Set.Icc a b)).card : ℝ)
      ≤ 1 + s*(b-a) := by
  classical
  let F := Finset.univ.filter (fun i : ι => (code i + c) / s ∈ Set.Icc a b)
  have hb := grid_card_le_span (F.map code) (a*s-c) (b*s-c)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) hs.le])
    (by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.1 ht
      have hh : (code i + c) / s ∈ Set.Icc a b := (Finset.mem_filter.1 hi).2
      exact ⟨by linarith [(le_div_iff₀ hs).1 hh.1], by linarith [(div_le_iff₀ hs).1 hh.2]⟩)
  rw [Finset.card_map] at hb
  change (F.card : ℝ) ≤ _
  linarith

/-- A concrete central-quarter grid. Distinct cells and offsets have distinct codes. -/
def gridCode {K D : ℕ} (hD : 0 < D) : (Fin K × Fin D) ↪ ℕ where
  toFun p := D*(4*p.1.val) + p.2.val
  inj' := by
    rintro ⟨i,r⟩ ⟨j,q⟩ h
    change D*(4*i.val) + r.val = D*(4*j.val) + q.val at h
    have h₁ := congrArg (· / D) h
    have h₂ := congrArg (· % D) h
    simp [Nat.mul_add_div hD, Nat.div_eq_of_lt r.isLt, Nat.div_eq_of_lt q.isLt] at h₁
    simp [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt q.isLt] at h₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext h₂)

/-- All offsets fall strictly in the central quarter of the corresponding cell. -/
def gridPoint {K D : ℕ} (hD : 0 < D) (p : Fin K × Fin D) : ℝ :=
  ((gridCode hD p : ℝ) + (3*(D:ℝ)+1)/2)/(4*(K:ℝ)*D)

theorem gridPoint_plateau {K D : ℕ} (hK : 0 < K) (hD : 0 < D)
    (p : Fin K × Fin D) :
    |(K:ℝ) * gridPoint hD p - (p.1.val + (1:ℝ)/2)| ≤ 1/8 := by
  have kd : (K:ℝ) ≠ 0 := by positivity
  have dd : (0:ℝ) < D := by exact_mod_cast hD
  have hr : (p.2.val : ℝ) + 1 ≤ D := by exact_mod_cast p.2.isLt
  have hn : (0:ℝ) ≤ p.2.val := by positivity
  simp only [gridPoint, gridCode, Function.Embedding.coeFn_mk, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [abs_le]
  constructor <;> field_simp [kd, dd.ne'] <;> nlinarith

/-- Some offset sees at most the mean number of bad sites. The estimate
depends on the sum of lengths, not on disjointness of the intervals. -/
theorem exists_grid_offset {K D J : ℕ} (hK : 0 < K) (hD : 0 < D)
    (a b : Fin J → ℝ) (hab : ∀ j, a j ≤ b j) :
    ∃ r : Fin D,
      (((Finset.univ : Finset (Fin K × Fin D)).filter (fun p =>
        (∃ j, gridPoint hD p ∈ Set.Icc (a j) (b j)) ∧ p.2 = r)).card : ℝ) ≤
        (J : ℝ)/D + 4*(K:ℝ)*∑ j, (b j-a j) := by
  classical
  let F (j : Fin J) := (Finset.univ : Finset (Fin K × Fin D)).filter
    (fun p => gridPoint hD p ∈ Set.Icc (a j) (b j))
  let U := Finset.univ.biUnion F
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hbound (j : Fin J) : ((F j).card : ℝ) ≤ 1 + (4*(K:ℝ)*D)*(b j-a j) :=
    grid_interval_hits (gridCode hD) _ _ _ _ (by positivity) (hab j)
  have hsum : (U.card : ℝ) ≤ (J:ℝ) + (4*(K:ℝ)*D)*∑ j, (b j-a j) := by
    have h : U.card ≤ ∑ j, (F j).card := Finset.card_biUnion_le
    calc
      (U.card : ℝ) ≤ ∑ j, ((F j).card : ℝ) := by exact_mod_cast h
      _ ≤ ∑ j, (1 + (4*(K:ℝ)*D)*(b j-a j)) := Finset.sum_le_sum fun j _ => hbound j
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  letI : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  have H := Finset.exists_sum_fiber_le_of_maps_to_of_sum_le_nsmul
    (s := U) (t := (Finset.univ : Finset (Fin D))) (f := Prod.snd)
    (w := fun _ => (1:ℝ)) (b := (J:ℝ)/D + 4*(K:ℝ)*∑ j, (b j-a j))
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
      convert hsum using 1 <;> field_simp <;> ring)
  obtain ⟨r,_,hr⟩ := H
  refine ⟨r,?_⟩
  have heq : (U.filter (fun p => p.2 = r)) =
      ((Finset.univ : Finset (Fin K × Fin D)).filter (fun p =>
        (∃ j, gridPoint hD p ∈ Set.Icc (a j) (b j)) ∧ p.2 = r)) := by
    ext p
    simp [U,F]
  simpa [heq] using hr

end CWL
#print axioms CWL.grid_interval_hits
#print axioms CWL.exists_grid_offset
