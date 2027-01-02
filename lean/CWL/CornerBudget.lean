import CWL.OwnerMerge

/-! Counts maximal straight pieces of an arbitrary simple oriented polyline
after collinear coalescence. No bound on the number of primitive segments is
needed; genuinely distinct turns are charged to the finite line arrangement. -/
noncomputable section
namespace CWL.Geometry
open CW4
open scoped BigOperators

def edgeDirection (v : ℕ→V 2) (j : ℕ) := v (j+1)-v j

def commonCarrier (ws : List (Wire 2)) (a b : V 2) :=
  ∃ e ∈ ws, ∃ s t : ℝ, a = e.atParam s ∧ b = e.atParam t

def turnIndices (d : ℕ→V 2) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun j => cross (d j) (d (j+1)) ≠ 0)

theorem mergedIndex_turn_count (d : ℕ→V 2) (k : ℕ) :
    mergedIndex d k = (turnIndices d k).card := by
  classical
  induction k with
  | zero => simp [mergedIndex,turnIndices]
  | succ k ih =>
    by_cases h : cross (d k) (d (k+1)) = 0
    · simp [mergedIndex,turnIndices,Finset.range_add_one,Finset.filter_insert,h] at ih ⊢
      exact ih
    · simp [mergedIndex,turnIndices,Finset.range_add_one,Finset.filter_insert,h] at ih ⊢
      exact ih

/-- k+1 primitive segments have at most 1+m² maximal geometric edges.
The vertices need only be injective on the finite list used by this path. -/
theorem maximal_edge_budget (ws : List (Wire 2)) (v : ℕ→V 2) (k : ℕ)
    (hs : Set.InjOn v (Set.Icc 0 (k+1)))
    (hcov : ∀ j ≤ k, commonCarrier ws (v j) (v (j+1))) :
    mergedIndex (edgeDirection v) k+1 ≤ ws.length^2+1 := by
  classical
  let S := turnIndices (edgeDirection v) k
  let F := fun j : ℕ => v (j+1)
  have hmem (j : ℕ) (hj : j ∈ S) : j < k ∧ cross (edgeDirection v j) (edgeDirection v (j+1)) ≠ 0 := by
    simpa [S,turnIndices] using hj
  have hinj : Set.InjOn F (S : Set ℕ) := by
    intro i hi j hj h
    have hi' := (hmem i hi).1
    have hj' := (hmem j hj).1
    have he := hs (x₁ := i+1) (x₂ := j+1) ⟨Nat.zero_le _,by omega⟩ ⟨Nat.zero_le _,by omega⟩ h
    omega
  have sub : S.image F ⊆ (turnCandidates ws).toFinset := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hlt,hneq⟩ := hmem j hj
    obtain ⟨e,he,s,t,ha,hb⟩ := hcov j hlt.le
    obtain ⟨f,hf,u,w,hc,hd⟩ := hcov (j+1) (by omega)
    apply List.mem_toFinset.mpr ∘ turn_mem_candidates
    refine ⟨e,he,f,hf,s,t,u,w,hb,hc,?_⟩
    simpa [F,edgeDirection,←ha,←hd] using hneq
  have hS : S.card ≤ ws.length^2 := calc
    S.card = (S.image F).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (turnCandidates ws).toFinset.card := Finset.card_le_card sub
    _ ≤ (turnCandidates ws).length := List.toFinset_card_le _
    _ = _ := turnCandidates_length ws
  rw [mergedIndex_turn_count]; exact Nat.succ_le_succ hS

#print axioms maximal_edge_budget
end CWL.Geometry
