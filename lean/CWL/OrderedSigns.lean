import Mathlib

/-! Exact ternary sign bookkeeping along a nondegenerate ordered edge
(or an ordered union of disjoint edges on one canonical support line).
A cut may coincide with a sample. -/

noncomputable section
namespace CWL.Geometry

inductive GateSign where
  | neg | zero | pos
  deriving DecidableEq, Fintype

def gateSign (y : ℝ) : GateSign := if y < 0 then .neg else if y = 0 then .zero else .pos

def GateSign.flip : GateSign → GateSign
  | .neg => .pos
  | .pos => .neg
  | .zero => .zero

theorem gateSign_neg (y : ℝ) : gateSign (-y) = (gateSign y).flip := by
  rcases lt_trichotomy y 0 with h | h | h
  · simp [gateSign, h, not_lt.mpr (by linarith : 0 ≤ -y), ne_of_gt (by linarith : 0 < -y),
      GateSign.flip]
  · subst y; simp [gateSign, GateSign.flip]
  · simp [gateSign, not_lt.mpr h.le, ne_of_gt h, (by linarith : -y < 0), GateSign.flip]

/-- First nonnegative sample, equality at that sample, reverse orientation.
The unused endpoint/equality code is reserved for the identically-zero gate. -/
abbrev CutCode (K : ℕ) := Fin (K+1) × Bool × Bool

def cutSign {K : ℕ} (c : CutCode K) (i : Fin K) : GateSign :=
  if c.1.val = K ∧ c.2.1 = true then .zero else
  let v : GateSign := if i.val < c.1.val then .neg else
                      if i.val = c.1.val ∧ c.2.1 = true then .zero else .pos
  if c.2.2 then v.flip else v

/-- A strictly increasing profile has one threshold, with an optional tie. -/
theorem strict_inc_cut {K : ℕ} (y : Fin K → ℝ) (hy : StrictMono y) :
    ∃ (m : Fin (K+1)) (tie : Bool), ¬(m.val = K ∧ tie = true) ∧
      ∀ i, cutSign (m,tie,false) i = gateSign (y i) := by
  classical
  let S := Finset.univ.filter (fun i : Fin K => 0 ≤ y i)
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : m ∈ S := Finset.min'_mem _ _
    have h0 : 0 ≤ y m := (Finset.mem_filter.mp hm).2
    refine ⟨m.castSucc, decide (y m = 0), by simp [Nat.ne_of_lt m.isLt], ?_⟩
    intro i
    rcases lt_trichotomy i m with hi | hi | hi
    · have hn : y i < 0 := by
        by_contra! ha
        exact (not_le.mpr hi) (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
      have hc : i.val < m.val := hi
      simp [cutSign, Nat.ne_of_lt m.isLt, hc, gateSign, hn]
    · subst i
      by_cases e : y m = 0
      · simp [cutSign, Nat.ne_of_lt m.isLt, e, gateSign]
      · simp [cutSign, Nat.ne_of_lt m.isLt, e, gateSign, not_lt.mpr h0]
    · have hp : 0 < y i := lt_of_le_of_lt h0 (hy hi)
      have hc : m.val < i.val := hi
      simp [cutSign, Nat.ne_of_lt m.isLt, not_lt.mpr hc.le, ne_of_gt hc, gateSign,
        not_lt.mpr hp.le, ne_of_gt hp]
  · refine ⟨Fin.last K, false, by simp, ?_⟩
    intro i
    have hn : y i < 0 := by
      by_contra! ha
      exact hS ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    simp [cutSign, Fin.last, i.isLt, gateSign, hn]

/-- Includes zero slope, coincident thresholds, and both orientations. -/
theorem affine_gate_code {K : ℕ} (x : Fin K → ℝ) (hx : StrictMono x) (a b : ℝ) :
    ∃ c : CutCode K, cutSign c = fun i => gateSign (a*x i+b) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · let y := fun i => -(a*x i+b)
    have hy : StrictMono y := by
      intro i j hij
      have := mul_lt_mul_of_neg_left (hx hij) ha
      dsimp [y]; linarith
    obtain ⟨m,t,he,hh⟩ := strict_inc_cut y hy
    refine ⟨(m,t,true),?_⟩
    funext i
    have h : cutSign (m,t,true) i = (cutSign (m,t,false) i).flip := by simp [cutSign, he]
    rw [h,hh,←gateSign_neg]; simp [y]
  · subst a
    rcases lt_trichotomy b 0 with hb | hb | hb
    · refine ⟨(Fin.last K,false,false),?_⟩; funext i
      simp [cutSign, Fin.last, i.isLt, gateSign, hb]
    · subst b; refine ⟨(Fin.last K,true,false),?_⟩; funext i
      simp [cutSign, Fin.last, gateSign]
    · refine ⟨(Fin.last K,false,true),?_⟩; funext i
      simp [cutSign, Fin.last, i.isLt, gateSign, not_lt.mpr hb.le, ne_of_gt hb, GateSign.flip]
  · have hy : StrictMono (fun i => a*x i+b) := by
      intro i j hij; exact add_lt_add_right (mul_lt_mul_of_pos_left (hx hij) ha) _
    obtain ⟨m,t,_,hh⟩ := strict_inc_cut _ hy
    exact ⟨(m,t,false),funext hh⟩

def ternaryCutWords (K : ℕ) : Finset (Fin K → GateSign) :=
  Finset.univ.image (@cutSign K)

/-- At most 4(K+1) ternary gate words for any strictly ordered coordinate list;
the codebook does not depend on the actual positions. -/
theorem ternaryCutWords_card (K : ℕ) : (ternaryCutWords K).card ≤ 4*(K+1) := by
  calc
    _ ≤ (Finset.univ : Finset (CutCode K)).card := Finset.card_image_le
    _ = _ := by simp [CutCode]; omega

theorem affine_gate_in_cutWords {K : ℕ} (x : Fin K → ℝ) (hx : StrictMono x) (a b : ℝ) :
    (fun i => gateSign (a*x i+b)) ∈ ternaryCutWords K := by
  obtain ⟨c,h⟩ := affine_gate_code x hx a b
  exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,h⟩

#print axioms affine_gate_in_cutWords
#print axioms ternaryCutWords_card
end CWL.Geometry
