import CW2.Network

noncomputable section
namespace CW2

abbrev Instruction := ℕ × (Point → Point)

def programCost : List Instruction → ℕ
  | [] => 0
  | op::tail => op.1 + programCost tail

def programEval : List Instruction → Point → Point
  | [] => id
  | op::tail => programEval tail ∘ op.2

theorem program_compiles {α : ℝ} (ops : List Instruction)
    (h : ∀ op∈ops, Compiles α op.1 op.2) :
    Compiles α (programCost ops) (programEval ops) := by
  induction ops with
  | nil =>
    have hc := compiles_affine α Affine.ident
    have he : (id : Point → Point) = Affine.ident.run := by funext z; simp
    rw [show programEval [] = id by rfl, he]; exact hc
  | cons op tail ih =>
    exact compiles_seq (h op (by simp)) (ih (fun op' hop => h op' (List.mem_cons_of_mem op hop)))

theorem programCost_append (l r : List Instruction) :
    programCost (l++r) = programCost l + programCost r := by
  induction l with
  | nil => simp [programCost]
  | cons op l ih => simp [programCost,ih,add_assoc]

theorem programEval_append (l r : List Instruction) (z : Point) :
    programEval (l++r) z = programEval r (programEval l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons op l ih => simp [programEval,ih]

/-- A finite sequence of row writes: a uniform bound on each normalized
increment supplies the tube in which subsequent writes are justified. -/
theorem accumulate_horizontal (q p ε : ℝ) (hε : 0 ≤ ε)
    (ops : List (ℝ × (Point → Point))) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ b∈ops, 0 ≤ b.1 ∧
      ∀ v : ℝ, |v| ≤ M+(ops.map Prod.fst).sum-b.1 →
      ∃ u : ℝ, |u| ≤ b.1 ∧ b.2 (q+ε*v,p)=(q+ε*(v+u),p))
    (v : ℝ) (hv : |v|≤M) :
    ∃ v' : ℝ, |v'-v| ≤ (ops.map Prod.fst).sum ∧
      ops.foldl (fun z op => op.2 z) (q+ε*v,p) = (q+ε*v',p) := by
  induction ops generalizing M v with
  | nil => exact ⟨v,by simp,by simp⟩
  | cons op l ih =>
    have hop := h op (by simp)
    have ht : ∀ x∈l, 0≤x.1 := fun x hx => (h x (List.mem_cons_of_mem op hx)).1
    have hs : 0≤(l.map Prod.fst).sum := by
      apply List.sum_nonneg; intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx; exact ht _ hj
    obtain ⟨u,hu,hou⟩ := hop.2 v (by simp only [List.map_cons,List.sum_cons]; linarith)
    have htail : ∀ b∈l, 0 ≤ b.1 ∧ ∀ z : ℝ, |z| ≤ (M+op.1)+(l.map Prod.fst).sum-b.1 →
        ∃ t : ℝ, |t| ≤ b.1 ∧ b.2 (q+ε*z,p)=(q+ε*(z+t),p) := by
      intro b hb
      have hh := h b (List.mem_cons_of_mem op hb)
      refine ⟨hh.1,fun z hz => hh.2 z ?_⟩
      simp only [List.map_cons,List.sum_cons]; linarith
    obtain ⟨w,hw,hout⟩ := ih (M+op.1) (by linarith [hop.1]) htail (v+u)
      ((abs_add_le v u).trans (add_le_add hv hu))
    refine ⟨w,?_,?_⟩
    · calc
        |w-v| = |(w-(v+u))+u| := by congr 1; ring
        _ ≤ |w-(v+u)|+|u| := abs_add_le _ _
        _ ≤ (l.map Prod.fst).sum + op.1 := add_le_add hw hu
        _ = _ := by simp [add_comm]
    · simp only [List.foldl_cons,hou,hout]

end CW2
