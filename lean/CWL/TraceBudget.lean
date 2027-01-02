import CWL.CanonicalTwo
import CWL.Bumps

/-! Lift genuine state equality to approximation error, and aggregate the
erased CLOSED original-input intervals over layers. No disjointness or
sum of lengths of connected components is needed. -/
noncomputable section
namespace CWL
open CW4 Set

def layerState (W : ℕ → Row 2) (j : ℕ) (x : ℝ) : Vec 2 :=
  run 0 W (inputTwo x) j

theorem layerState_eq_propagate (W : ℕ → Row 2) {j k : ℕ} (hjk : j ≤ k) {a b : ℝ}
    (heq : layerState W j a = layerState W j b) :
    layerState W k a = layerState W k b := by
  induction k with
  | zero => simpa [show j = 0 by omega] using heq
  | succ k ih =>
    by_cases h : j = k+1
    · simpa only [h] using heq
    · have hk : j ≤ k := by omega
      have ht := ih hk
      exact congrArg (fun y => coordAct 0 (affineStep (W k) y)) ht

def scalarOutput (W : ℕ → Row 2) (L : ℕ) (x : ℝ) : ℝ :=
  affineStep (W L) (layerState W L x) 0

theorem layerState_eq_output (W : ℕ → Row 2) {j L : ℕ} (hj : j ≤ L) {a b : ℝ}
    (heq : layerState W j a = layerState W j b) :
    scalarOutput W L a = scalarOutput W L b := by
  unfold scalarOutput
  rw [layerState_eq_propagate W hj heq]

theorem encodeReluPadded (n : Net 0 1 1) (hw : BoundWidth 2 n) (L : ℕ) (hL : n.depth ≤ L) :
    ∃ W : ℕ → Row 2, ∀ x ∈ seg, scalarOutput W L x = n.eval (vec1 x) 0 := by
  obtain ⟨w, hw'⟩ := canonical_two n hw hL
  exact ⟨weights w,fun x hx => (hw' x hx).symm⟩

theorem true_state_short {W : ℕ → Row 2} {L j : ℕ} (hj : j ≤ L)
    {g : ℝ → ℝ} (hg : UnitC2 g) {ε : ℝ}
    (herr : ∀ x ∈ seg, |scalarOutput W L x-(1/4+x/4+g x/8)| ≤ ε)
    {a b : ℝ} (ha : a ∈ seg) (hb : b ∈ seg) (hab : a ≤ b)
    (heq : layerState W j a = layerState W j b) :
    b-a ≤ 16*ε :=
  short_fiber hg herr ha hb hab (layerState_eq_output W hj heq)

/-- A deletion list uses pairs of original input coordinates, not
parameterizations of a trimmed line or a merged arc. -/
abbrev InputSpans := List (ℝ × ℝ)
def spanUnion (S : InputSpans) : Set ℝ :=
  {x | ∃ ab ∈ S, x ∈ Icc ab.1 ab.2}

def spanLength (S : InputSpans) : ℝ :=
  (S.map (fun ab => ab.2-ab.1)).sum

private lemma spanUnion_append (A B : InputSpans) :
    spanUnion (A++B) = spanUnion A ∪ spanUnion B := by
  ext x
  simp only [spanUnion,mem_setOf_eq,List.mem_append,mem_union]
  aesop

private lemma bound_spanLength {S : InputSpans} {δ : ℝ}
    (hs : ∀ ab ∈ S, ab.2-ab.1 ≤ δ) : spanLength S ≤ (S.length:ℝ)*δ := by
  induction S with
  | nil => simp [spanLength]
  | cons ab S ih =>
    have h₁ := hs ab (by simp)
    have h₂ := ih (fun a ha => hs a (by simp [ha]))
    simp [spanLength,List.length_cons] at *
    linarith

/-- One stage, including point-event exceptions offered as degenerate spans. -/
structure PrunedLayer (z : ℝ → Vec 2) (old next : Set ℝ) (oldBad : Set ℝ) where
  lost : InputSpans
  valid : ∀ ab ∈ lost, ab.1 ∈ seg ∧ ab.2 ∈ seg ∧ ab.1 ≤ ab.2 ∧ z ab.1 = z ab.2
  cover : old ⊆ next ∪ spanUnion lost
  inherited : next ⊆ old
  survivors_injective : InjOn z (next \ (oldBad ∪ spanUnion lost))

def erasedInputs (B : ℕ → InputSpans) (j : ℕ) : InputSpans :=
  match j with
  | 0 => []
  | j+1 => erasedInputs B j ++ B j

theorem erasedInputs_mono (B : ℕ → InputSpans) {i j : ℕ} (h : i ≤ j) :
    spanUnion (erasedInputs B i) ⊆ spanUnion (erasedInputs B j) := by
  induction j with
  | zero =>
    have h' : i=0 := by omega
    rw [h']
  | succ j ih =>
    by_cases H : i = j+1
    · rw [H]
    · have h' : i ≤ j := by omega
      rw [erasedInputs,spanUnion_append]
      exact (ih h').trans subset_union_left

/-- Stagewise quadratic bounds accumulate to a cubic bound. -/
theorem erasedInputs_count (B : ℕ → InputSpans) (C L : ℕ)
    (h : ∀ j < L, (B j).length ≤ C*(j+1)^2) :
    (erasedInputs B L).length ≤ C*L^3 := by
  have H (k : ℕ) (hk : k ≤ L) : (erasedInputs B k).length ≤ k*(C*L^2) := by
    induction k with
    | zero => simp [erasedInputs]
    | succ k ih =>
      have h₁ : k < L := by omega
      have hk' : (k+1)^2 ≤ L^2 := Nat.pow_le_pow_left hk _
      have h₂ : (B k).length ≤ C*L^2 := (h k h₁).trans (Nat.mul_le_mul_left C hk')
      simp only [erasedInputs,List.length_append,Nat.succ_mul]
      omega
  calc _ ≤ L*(C*L^2) := H L le_rfl
       _ = _ := by ring

theorem all_erased_short (W : ℕ → Row 2) {L : ℕ} (B : ℕ → InputSpans)
    {ε : ℝ}
    (hfiber : ∀ x ∈ seg, ∀ y ∈ seg, x ≤ y → scalarOutput W L x = scalarOutput W L y → y-x ≤ 16*ε)
    (hvalid : ∀ j < L, ∀ ab ∈ B j, ab.1 ∈ seg ∧ ab.2 ∈ seg ∧ ab.1 ≤ ab.2 ∧
      layerState W (j+1) ab.1 = layerState W (j+1) ab.2) :
    ∀ ab ∈ erasedInputs B L, ab.1 ∈ seg ∧ ab.2 ∈ seg ∧ ab.1 ≤ ab.2 ∧ ab.2-ab.1 ≤ 16*ε := by
  have H (k : ℕ) (hk : k ≤ L) : ∀ ab ∈ erasedInputs B k,
      ab.1 ∈ seg ∧ ab.2 ∈ seg ∧ ab.1 ≤ ab.2 ∧ ab.2-ab.1 ≤ 16*ε := by
    induction k with
    | zero => simp [erasedInputs]
    | succ k ih =>
      intro ab hab
      rw [erasedInputs,List.mem_append] at hab
      rcases hab with h|h
      · exact ih (by omega) ab h
      · obtain ⟨ha,hb,hle,heq⟩ := hvalid k (by omega) ab h
        exact ⟨ha,hb,hle,hfiber _ ha _ hb hle (layerState_eq_output W hk heq)⟩
  exact H L le_rfl

/-- Conditional composition theorem. Its geometric premises are the
actual stack certificates and their quadratic per-layer counts.
All later contamination, survivor and length conclusions are derived. -/
theorem certify_mask_trace (W : ℕ → Row 2) {L : ℕ} (C : ℕ)
    (K : ℕ → Set ℝ) (B : ℕ → InputSpans)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hfiber : ∀ x ∈ seg, ∀ y ∈ seg, x ≤ y → scalarOutput W L x = scalarOutput W L y → y-x ≤ 16*ε)
    (h₀ : K 0 = seg)
    (hStep : ∀ j < L, K j ⊆ K (j+1) ∪ spanUnion (B j))
    (hvalid : ∀ j < L, ∀ ab ∈ B j, ab.1 ∈ seg ∧ ab.2 ∈ seg ∧ ab.1 ≤ ab.2 ∧
      layerState W (j+1) ab.1 = layerState W (j+1) ab.2)
    (hInj : ∀ j < L, InjOn (layerState W (j+1))
      (K (j+1) \ spanUnion (erasedInputs B (j+1))))
    (hCount : ∀ j < L, (B j).length ≤ C*(j+1)^2) :
    ∃ bad : InputSpans,
      bad.length ≤ C*L^3 ∧
      spanLength bad ≤ 16*ε*((C*L^3 : ℕ):ℝ) ∧
      (∀ ab ∈ bad, ab.1 ∈ seg ∧ ab.2 ∈ seg ∧ ab.1 ≤ ab.2) ∧
      (∀ j ≤ L, seg \ spanUnion bad ⊆ K j) ∧
      (∀ j ≤ L, InjOn (layerState W j) (seg \ spanUnion bad)) := by
  let bad := erasedInputs B L
  have hCard := erasedInputs_count B C L hCount
  have hgood := all_erased_short W B hfiber hvalid
  have hLen := bound_spanLength (fun ab hab => (hgood ab hab).2.2.2)
  have hCard' : (bad.length:ℝ) ≤ ((C*L^3:ℕ):ℝ) := by exact_mod_cast hCard
  have hCov (j : ℕ) (hj : j ≤ L) : seg ⊆ K j ∪ spanUnion (erasedInputs B j) := by
    induction j with
    | zero => rw [h₀]; exact subset_union_left
    | succ j ih =>
      intro x hx
      rw [erasedInputs,spanUnion_append]
      rcases ih (by omega) hx with h|h
      · rcases hStep j (by omega) h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  have surv (j : ℕ) (hj : j ≤ L) : seg \ spanUnion bad ⊆ K j := by
    intro x hx
    rcases hCov j hj hx.1 with h|h
    · exact h
    · exact False.elim (hx.2 ((erasedInputs_mono B hj) h))
  refine ⟨bad,hCard,?_,?_,surv,?_⟩
  · calc spanLength bad ≤ (bad.length:ℝ)*(16*ε) := hLen
         _ ≤ ((C*L^3:ℕ):ℝ)*(16*ε) := mul_le_mul_of_nonneg_right hCard' (by positivity)
         _ = _ := by ring
  · intro ab hab; exact ⟨(hgood ab hab).1,(hgood ab hab).2.1,(hgood ab hab).2.2.1⟩
  · intro j hj
    cases j with
    | zero =>
      intro a ha b hb h
      simpa [layerState,run,inputTwo] using congrFun h (0 : Fin 2)
    | succ j =>
      apply (hInj j (by omega)).mono
      intro x hx
      exact ⟨surv _ hj hx,fun H => hx.2 ((erasedInputs_mono B hj) H)⟩

/-- Conversion of a list of closed intervals to a finite-index family. -/
theorem finite_bad_intervals (S : InputSpans) (C L : ℕ) {ε : ℝ}
    (hcard : S.length ≤ C*L^3)
    (hlen : spanLength S ≤ 16*ε*((C*L^3:ℕ):ℝ))
    (hvalid : ∀ ab ∈ S, ab.1 ≤ ab.2) :
    ∃ (J : ℕ) (a b : Fin J → ℝ),
      J ≤ C*L^3 ∧ (∀ j, a j ≤ b j) ∧
      (∑ j : Fin J, (b j-a j)) ≤ (16*C:ℝ)*(L:ℝ)^3*ε ∧
      ∀ x : ℝ, (∀ j, x ∉ Icc (a j) (b j)) → x ∉ spanUnion S := by
  let a : Fin S.length → ℝ := fun j => (S.get j).1
  let b : Fin S.length → ℝ := fun j => (S.get j).2
  refine ⟨S.length,a,b,hcard,fun j => hvalid _ (List.get_mem ..),?_,?_⟩
  · have he : (∑ j : Fin S.length, (b j - a j)) = spanLength S := by
      rw [← List.sum_ofFn]
      dsimp [spanLength,a,b]
      congr 1
      exact (List.ofFn_getElem_eq_map S (fun ab => ab.2-ab.1))
    rw [he]
    exact hlen.trans (le_of_eq (by push_cast; ring))
  · intro x hx he
    obtain ⟨ab,hab,hx'⟩ := he
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hab
    apply hx i
    change x ∈ Icc (S.get i).1 (S.get i).2
    rw [hi]
    exact hx'

/-- A single trace family must be fixed before sample selection. All geometry
certificates are in this record; they depend on the weights, not on the
approximated target or error. Degenerate point exceptions may be carried
as spans with equal endpoints. -/
structure TraceFamily (W : ℕ → Row 2) (L C : ℕ) where
  retained : ℕ → Set ℝ
  lost : ℕ → InputSpans
  start : retained 0 = seg
  cover : ∀ j < L, retained j ⊆ retained (j+1) ∪ spanUnion (lost j)
  valid : ∀ j < L, ∀ ab ∈ lost j,
    ab.1 ∈ seg ∧ ab.2 ∈ seg ∧ ab.1 ≤ ab.2 ∧
      layerState W (j+1) ab.1 = layerState W (j+1) ab.2
  injective : ∀ j < L, InjOn (layerState W (j+1))
      (retained (j+1) \ spanUnion (erasedInputs lost (j+1)))
  count : ∀ j < L, (lost j).length ≤ C*(j+1)^2

def traceGood {W : ℕ → Row 2} {L C : ℕ} (F : TraceFamily W L C) (x : ℝ) : Prop :=
  x ∈ seg ∧ x ∉ spanUnion (erasedInputs F.lost L)

/-- A chosen trace family has a uniformly small total bad-interval budget
whenever the actual output satisfies the short-fiber requirement. -/
theorem trace_badIntervals {W : ℕ → Row 2} {L C : ℕ} (F : TraceFamily W L C) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hfiber : ∀ x ∈ seg, ∀ y ∈ seg, x ≤ y →
      scalarOutput W L x = scalarOutput W L y → y-x ≤ 16*ε) :
    ∃ (J : ℕ) (a b : Fin J → ℝ),
      J ≤ (16*C)*L^3 ∧ (∀ j, a j ≤ b j) ∧
      (∑ j : Fin J, (b j-a j)) ≤ ((16*C:ℕ):ℝ)*(L:ℝ)^3*ε ∧
      ∀ x ∈ seg, (∀ j, x ∉ Icc (a j) (b j)) → traceGood F x := by
  let S := erasedInputs F.lost L
  have hc : S.length ≤ C*L^3 := erasedInputs_count F.lost C L F.count
  have hgood := all_erased_short W F.lost hfiber F.valid
  have hl : spanLength S ≤ 16*ε*((C*L^3:ℕ):ℝ) := by
    have H := bound_spanLength (fun ab hab => (hgood ab hab).2.2.2)
    have H' : (S.length:ℝ) ≤ ((C*L^3:ℕ):ℝ) := by exact_mod_cast hc
    calc spanLength S ≤ (S.length:ℝ)*(16*ε) := H
         _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left H' (by positivity)
  obtain ⟨J,a,b,hJ,hab,hLen,hAvoid⟩ := finite_bad_intervals S C L hc hl
    (fun ab hab => (hgood ab hab).2.2.1)
  refine ⟨J,a,b,hJ.trans (Nat.mul_le_mul_right (L^3) (by omega)),hab,?_,?_⟩
  · exact hLen.trans (by push_cast; exact le_refl _)
  · intro x hx havoid
    exact ⟨hx,hAvoid x havoid⟩

def familyGood (C : ℕ) (F : ∀ (L : ℕ) (w : Coord 2 L → ℝ), TraceFamily (weights w) L C)
    (L : ℕ) (w : Coord 2 L → ℝ) (_ε x : ℝ) : Prop :=
  traceGood (F L w) x

/-- This is precisely the finite-interval premise consumed by pull_badIntervals.
The family of genuine geometric traces is external to this composition lemma. -/
theorem familyGood_badIntervals (C : ℕ)
    (F : ∀ (L : ℕ) (w : Coord 2 L → ℝ), TraceFamily (weights w) L C)
    (L : ℕ) (ε : ℝ) (w : Coord 2 L → ℝ)
    (_hL : 0 < L) (hε : 0 < ε) (_he : ε < 1/16)
    (hf : ∀ x ∈ seg, ∀ y ∈ seg, x ≤ y → scalarTwo w x = scalarTwo w y → y-x ≤ 16*ε) :
    ∃ (J : ℕ) (a b : Fin J → ℝ),
      J ≤ (16*C)*L^3 ∧ (∀ j, a j ≤ b j) ∧
      (∑ j : Fin J, (b j-a j)) ≤ ((16*C:ℕ):ℝ)*(L:ℝ)^3*ε ∧
      ∀ x ∈ seg, (∀ j, x ∉ Icc (a j) (b j)) → familyGood C F L w ε x :=
  trace_badIntervals (F L w) hε.le hf

#print axioms encodeReluPadded
#print axioms true_state_short
#print axioms certify_mask_trace
#print axioms familyGood_badIntervals
end CWL
