import CW2.FastScanPlan
import CW2.MergeCoarse

noncomputable section
namespace CW2.Fusion

/-- The later horizontal marker contains every breakpoint of the earlier one. -/
def Subknots (g h : HingeSum) : Prop :=
  ∀ x∈g.knots.map Prod.fst, x∈h.knots.map Prod.fst

def PassNested (γ : ℝ) (p q : ScanSpec) : Prop :=
  Subknots (p.marker γ) (q.marker γ)

theorem marker_support (a w : ℝ) (v : ℕ→ℝ) (m : ℕ) (x : ℝ) :
    x∈(marker a w v m).knots.map Prod.fst ↔
      ∃ j : ℕ, 0 < j ∧ j ≤ m ∧ (x=edge a j-w ∨ x=edge a j+w) := by
  induction m with
  | zero => simp [marker]
  | succ m ih =>
    simp only [marker,HingeSum.plus,List.map_append,List.mem_append,ih,ramp,List.map_cons,
      List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (⟨j,hj,hj',he⟩|he|he)
      · exact ⟨j,hj,by omega,he⟩
      · exact ⟨m+1,by omega,le_rfl,Or.inl he⟩
      · exact ⟨m+1,by omega,le_rfl,Or.inr he⟩
    · rintro ⟨j,hj,hj',he⟩
      by_cases h : j ≤ m
      · exact Or.inl ⟨j,hj,h,he⟩
      · have e : j=m+1 := by omega
        subst j
        exact Or.inr he

/-- Uniform dyadic refinement, including the same-scale case d=1. -/
theorem marker_refines (a b w : ℝ) (m n d : ℕ) (hd : 0 < d)
    (hm : n=d*m) (ha : a=(d:ℝ)*b) (u v : ℕ→ℝ) :
    Subknots (marker a w u (m-1)) (marker b w v (n-1)) := by
  intro x hx
  obtain ⟨j,hj,hj',he⟩ := (marker_support a w u (m-1) x).mp hx
  have hjm : j < m := by omega
  have hn : d*j < n := by rw [hm]; exact Nat.mul_lt_mul_of_pos_left hjm hd
  have hpos : 0 < d*j := Nat.mul_pos hd hj
  have hcent : edge a j=edge b (d*j) := by simp [edge,ha,Nat.cast_mul]; ring
  exact (marker_support b w v (n-1) x).mpr ⟨d*j,hpos,by omega,by simpa only [hcent] using he⟩

theorem pass_refines (γ : ℝ) {p q : ScanSpec} (d : ℕ) (hd : 0 < d)
    (hm : q.blocks=d*p.blocks) (ha : p.scale=(d:ℝ)*q.scale) : PassNested γ p q :=
  marker_refines p.scale q.scale (γ/4) p.blocks q.blocks d hd hm ha p.marks q.marks

/-- Standalone raw scanner, extensionally equal to the batched reader's rawScanner. -/
def rawChain (α γ ε : ℝ) : List Fast.PlannedPass→Point→Point
  | [] => id
  | t::ps => rawChain α γ ε ps ∘ marked (t.spec.marker γ).run
      (FastReadout.deposition α t.θ (t.spec.scale/2) ε t.spec.word (t.spec.hat γ).run)

def passCost (p : ScanSpec) : ℕ := 4*p.word.length+10*p.blocks
def chainCost (pl : List Fast.PlannedPass) : ℕ := (pl.map fun t => passCost t.spec).sum

private theorem merge_shear (g h : HingeSum) :
    shearX h.run ∘ shearX (g.scale (-1)).run =
      shearX (h.merge (g.scale (-1))).run := by
  funext z
  rcases z with ⟨x,y⟩
  apply Prod.ext
  · simp [shearX,Function.comp_def,HingeSum.run_scale]; ring
  · rfl

private theorem removeMark_eq (g : HingeSum) :
    removeMark g.run = shearX (g.scale (-1)).run := by
  funext z; simp [removeMark,shearX,HingeSum.run_scale,sub_eq_add_neg]

/-- Keep the previous marker installed until the next one is merged into it.
Only the final marker needs a separate undo. -/
theorem compiles_attached {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (pl : List Fast.PlannedPass) (prev : HingeSum) (γ ε : ℝ) (mmax : ℕ)
    (hprev : prev.knots.length ≤ 2*mmax)
    (hmax : ∀ t∈pl, t.spec.blocks ≤ mmax)
    (hp : ∀ t∈pl, Subknots prev (t.spec.marker γ))
    (hn : List.Pairwise (fun t u : Fast.PlannedPass => PassNested γ t.spec u.spec) pl) :
    Compiles α (chainCost pl+4*mmax) (rawChain α γ ε pl ∘ shearX (prev.scale (-1)).run) := by
  induction pl generalizing prev with
  | nil =>
    have hc := compiles_shearX ha hb (prev.scale (-1))
    apply compiles_mono (by simpa [rawChain,Function.comp_def] using hc)
    simp [chainCost]; omega
  | cons t pl ih =>
    let m := t.spec.marker γ
    let h := t.spec.hat γ
    let D := FastReadout.deposition α t.θ (t.spec.scale/2) ε t.spec.word h.run
    have hsub : ∀ x∈(prev.scale (-1)).knots.map Prod.fst, x∈m.knots.map Prod.fst := by
      rw [scale_positions]
      exact hp t List.mem_cons_self
    let joint := m.merge (prev.scale (-1))
    have hc1 := compiles_shearX ha hb joint
    have hc2 := FastReadout.deposition_compiles (θ:=t.θ) ha hb (t.spec.scale/2) ε t.spec.word h
    have hm : m.knots.length ≤ 2*t.spec.blocks := by simp [m,ScanSpec.marker]
    have hh : h.knots.length ≤ 3*t.spec.blocks := by simp [h,ScanSpec.hat]
    have hnest := List.pairwise_cons.mp hn
    have hc3 := ih m (hm.trans (Nat.mul_le_mul_left 2 (hmax t List.mem_cons_self)))
        (fun u hu => hmax u (List.mem_cons_of_mem _ hu))
        (fun u hu => hnest.1 u hu) hnest.2
    have he : rawChain α γ ε (t::pl) ∘ shearX (prev.scale (-1)).run =
        (rawChain α γ ε pl ∘ shearX (m.scale (-1)).run) ∘
          (D ∘ shearX joint.run) := by
      change (rawChain α γ ε pl ∘ marked m.run D) ∘ shearX (prev.scale (-1)).run = _
      unfold marked
      rw [removeMark_eq m]
      simp only [Function.comp_assoc,show shearX m.run ∘ shearX (prev.scale (-1)).run =
        shearX joint.run from merge_shear prev m]
    rw [he]
    have hc := compiles_seq (compiles_seq hc1 hc2) hc3
    apply compiles_mono hc
    have hlen : joint.knots.length=m.knots.length := HingeSum.merge_length hsub
    simp only [chainCost,List.map_cons,List.sum_cons,passCost]
    omega

theorem compiles_chain {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (pl : List Fast.PlannedPass) (γ ε : ℝ) (mmax : ℕ)
    (hmax : ∀ t∈pl, t.spec.blocks ≤ mmax)
    (hn : List.Pairwise (fun t u : Fast.PlannedPass => PassNested γ t.spec u.spec) pl) :
    Compiles α (chainCost pl+4*mmax) (rawChain α γ ε pl) := by
  let z : HingeSum := ⟨0,0,[]⟩
  have hi : shearX (z.scale (-1)).run=id := by
    funext x; simp [z,shearX,HingeSum.run,hingeTerms,HingeSum.scale]
  have hc := compiles_attached ha hb pl z γ ε mmax (by simp [z]) hmax
    (by simp [Subknots,z]) hn
  simpa [hi,Function.comp_id] using hc

end CW2.Fusion

