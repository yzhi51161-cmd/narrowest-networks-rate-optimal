import CWL.CarrierMerge
import CWL.TaggedOrigins

/-! Canonical maximal-edge IDs and transfer from one layer's finite stack
to the next layer's fixed-degree endpoint and two-carrier intersection
catalogue. The run head is its original position in the cropped stack;
no new real-valued coordinates are charged at this step. -/
noncomputable section
open Set MvPolynomial
namespace CWL.Geometry
variable {σ : Type*} {m n : ℕ}

def turnAt (W : Fin n→PWire σ) (w : σ→ℝ) (t : ℕ→TaggedEdge m n) (i : ℕ) : Prop :=
  eval w (pDen (W (t i).carrier) (W (t (i+1)).carrier)) ≠ 0

def runHead (W : Fin n→PWire σ) (w : σ→ℝ) (t : ℕ→TaggedEdge m n) : ℕ→ℕ
  | 0 => 0
  | i+1 => by classical exact if turnAt W w t i then i+1 else runHead W w t i

theorem runHead_le (W : Fin n→PWire σ) (w : σ→ℝ) (t : ℕ→TaggedEdge m n) :
    ∀ i, runHead W w t i ≤ i := by
  intro i; induction i with
  | zero => rfl
  | succ i ih =>
    rw [runHead]; split <;> omega

theorem runHead_begins (W : Fin n→PWire σ) (w : σ→ℝ) (t : ℕ→TaggedEdge m n) :
    ∀ i, runHead W w t i = 0 ∨ turnAt W w t (runHead W w t i-1) := by
  intro i; induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [runHead]; split
    · rename_i h; right; simpa using h
    · exact ih

theorem runHead_mem {P : SiteMap σ m n} {W : Fin n→PWire σ} {w : σ→ℝ}
    {t : ℕ→TaggedEdge m n} {k : ℕ}
    (ok : ∀ i ≤ k, Ready P W w (t i))
    (nc : ∀ i ≤ k, (P (t i).a).value w ≠ (P (t i).b).value w)
    (join : ∀ i < k, (P (t i).b).value w = (P (t (i+1)).a).value w) :
    ∀ i ≤ k, range ((W (t (runHead W w t i)).carrier).evaluate w).atParam =
      range ((W (t i).carrier).evaluate w).atParam := by
  intro i; induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hik; rw [runHead]; split
    · rfl
    · rename_i hp
      exact (ih (by omega)).trans (parallel_ready_range (ok i (by omega)) (ok (i+1) hik)
        (nc i (by omega)) (nc (i+1) hik) (join i (by omega)) (not_not.mp hp))

def leftCorner (t : ℕ→TaggedEdge m n) : ℕ → CornerID n
  | 0 => .inl 0
  | i+1 => .inr ((t i).carrier,(t (i+1)).carrier)

def rightCorner (t : ℕ→TaggedEdge m n) (k i : ℕ) : CornerID n :=
  if i=k then .inl 1 else .inr ((t i).carrier,(t (i+1)).carrier)

theorem left_corner_site {P : SiteMap σ m n} {W : Fin n→PWire σ}
    {w : σ→ℝ} {ep : Fin 2→HomPoint σ} {t : ℕ→TaggedEdge m n} {k i : ℕ}
    (ok : ∀ j ≤ k, Ready P W w (t j))
    (join : ∀ j < k, (P (t j).b).value w = (P (t (j+1)).a).value w)
    (first : eval w (ep 0).den ≠ 0 ∧ (ep 0).value w = (P (t 0).a).value w)
    (hi : i ≤ k) (beg : i=0 ∨ turnAt W w t (i-1)) :
    let s := cornerValue W ep (leftCorner t i)
    eval w s.den ≠ 0 ∧ s.value w = (P (t i).a).value w := by
  cases i with
  | zero => exact first
  | succ j =>
    have h : turnAt W w t j := by simpa using beg
    have ht := transverse_seed_correct (ends:=ep) (ok j (by omega)) (ok (j+1) hi)
      (join j (by omega)) h
    exact ⟨ht.1,ht.2.trans (join j (by omega))⟩

theorem right_corner_site {P : SiteMap σ m n} {W : Fin n→PWire σ}
    {w : σ→ℝ} {ep : Fin 2→HomPoint σ} {t : ℕ→TaggedEdge m n} {k i : ℕ}
    (ok : ∀ j ≤ k, Ready P W w (t j))
    (join : ∀ j < k, (P (t j).b).value w = (P (t (j+1)).a).value w)
    (last : eval w (ep 1).den ≠ 0 ∧ (ep 1).value w = (P (t k).b).value w)
    (hi : i ≤ k) (stop : i=k ∨ turnAt W w t i) :
    let s := cornerValue W ep (rightCorner t k i)
    eval w s.den ≠ 0 ∧ s.value w = (P (t i).b).value w := by
  by_cases h : i=k
  · subst i; simpa only [rightCorner,if_pos rfl,cornerValue] using last
  · have hi' : i<k := by omega
    simpa only [rightCorner,if_neg h,cornerValue] using
      transverse_seed_correct (ends:=ep) (ok i hi) (ok (i+1) (by omega)) (join i hi')
        (show eval w (pDen (W (t i).carrier) (W (t (i+1)).carrier)) ≠ 0 from stop.resolve_left h)

/-- Both reinitialized endpoint tokens of a maximal run are nonpoles, evaluate
to its endpoints, and are supported on the single carrier used to label it. -/
theorem run_seed_correct {P : SiteMap σ m n} {W : Fin n→PWire σ} {rows : Fin 2→PRow σ}
    {w : σ→ℝ} {ep : Fin 2→HomPoint σ} {t : ℕ→TaggedEdge m n} {k i : ℕ}
    (ok : ∀ j ≤ k, Ready P W w (t j))
    (nc : ∀ j ≤ k, (P (t j).a).value w ≠ (P (t j).b).value w)
    (join : ∀ j < k, (P (t j).b).value w = (P (t (j+1)).a).value w)
    (first : eval w (ep 0).den ≠ 0 ∧ (ep 0).value w = (P (t 0).a).value w)
    (last : eval w (ep 1).den ≠ 0 ∧ (ep 1).value w = (P (t k).b).value w)
    (hi : i ≤ k) (stop : i=k ∨ turnAt W w t i) :
    let j := runHead W w t i
    let A := seedAt W rows ep (asSeed (leftCorner t j))
    let B := seedAt W rows ep (asSeed (rightCorner t k i))
    let line := ((W (t j).carrier).evaluate w).atParam
    (eval w A.den ≠ 0 ∧ A.value w = (P (t j).a).value w ∧ A.value w ∈ range line) ∧
    (eval w B.den ≠ 0 ∧ B.value w = (P (t i).b).value w ∧ B.value w ∈ range line) := by
  dsimp only; rw [seedAt_asSeed,seedAt_asSeed]
  let j := runHead W w t i
  have hj : j ≤ k := (runHead_le W w t i).trans hi
  have hA := left_corner_site ok join first hj (runHead_begins W w t i)
  have hB := right_corner_site ok join last hi stop
  refine ⟨⟨hA.1,hA.2,?_⟩,⟨hB.1,hB.2,?_⟩⟩
  · rw [hA.2]; exact (ok j hj).1.2
  · rw [hB.2,runHead_mem ok nc join i hi]; exact (ok i hi).2.2

theorem same_run_heads {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {u v : σ→ℝ}
    (h : ∀ q : StageQuery m n, Agree (eval u (stagePoly old new rows ends q))
      (eval v (stagePoly old new rows ends q))) (t : ℕ→TaggedEdge m n) :
    ∀ i, runHead new u t i = runHead new v t i := by
  intro i; induction i with
  | zero => rfl
  | succ i ih =>
    have hp : turnAt new u t i ↔ turnAt new v t i :=
      not_congr (stage_parallel h (.inr (t i).carrier) (.inr (t (i+1)).carrier))
    by_cases en : turnAt new u t i
    · simp only [runHead,if_pos en,if_pos (hp.mp en)]
    · simp only [runHead,if_neg en,if_neg (fun hv => en (hp.mpr hv)),ih]

#print axioms run_seed_correct
#print axioms same_run_heads
end CWL.Geometry
