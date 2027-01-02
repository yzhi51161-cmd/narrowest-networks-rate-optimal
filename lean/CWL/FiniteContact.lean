import CWL.SegmentContact

/-! Select the first crossing of a retained finite stack without analyzing
the parameterized networks a second time. Any genuine first contact is in
the finite event book and can be compared using one oriented coordinate. -/
noncomputable section
namespace CWL.Geometry
open CW4 Set

def orderAxis (e : Wire 2) : Fin 2 := if e.dir 0 = 0 then 1 else 0

theorem orderAxis_nonzero (e : Wire 2) (h : e.dir ≠ 0) : e.dir (orderAxis e) ≠ 0 := by
  by_cases hx : e.dir 0 = 0
  · have hy : e.dir 1 ≠ 0 := by intro hy; apply h; funext j; fin_cases j <;> simp [hx,hy]
    simpa [orderAxis,hx] using hy
  · simpa [orderAxis,hx] using hx

def alongLE (e : Wire 2) (p q : V 2) : Prop :=
  let j := orderAxis e
  if 0 < e.dir j then p j ≤ q j else q j ≤ p j

theorem alongLE_iff (e : Wire 2) (he : e.dir ≠ 0) (s t : ℝ) :
    alongLE e (e.atParam s) (e.atParam t) ↔ s ≤ t := by
  let j := orderAxis e
  have hn : e.dir j ≠ 0 := orderAxis_nonzero e he
  change (if 0 < e.dir j then e.atParam s j ≤ e.atParam t j else e.atParam t j ≤ e.atParam s j) ↔ _
  simp only [Wire.atParam_coord,add_le_add_iff_right]
  by_cases hp : 0 < e.dir j
  · simp [hp,mul_le_mul_iff_of_pos_right hp]
  · have hm : e.dir j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hn
    simp [hp,mul_le_mul_right_of_neg hm]

/-- Given line membership, two endpoint comparisons suffice for closed segment
membership, including a contact that is exactly an endpoint. -/
theorem segment_mem_comparisons {e : Wire 2} {p : V 2} (he : e.dir ≠ 0)
    (hl : ∃ s, e.atParam s = p) :
    (∃ s ∈ Icc (0:ℝ) 1, e.atParam s = p) ↔
      alongLE e (e.atParam 0) p ∧ alongLE e p (e.atParam 1) := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨(alongLE_iff e he 0 s).2 hs.1,(alongLE_iff e he s 1).2 hs.2⟩
  · obtain ⟨s,rfl⟩ := hl
    intro h
    exact ⟨s,⟨(alongLE_iff e he 0 s).1 h.1,(alongLE_iff e he s 1).1 h.2⟩,rfl⟩

/-- A finite stack with any contact has a lexicographically first old
edge/coordinate contact, also permitting overlapping and zero-length edges. -/
theorem earliest_on_stack {N : ℕ} (old : Fin N → Wire 2) (f : Wire 2)
    (hit : ∃ i s t, SegmentHit (old i) f s t) :
    ∃ i s t, SegmentHit (old i) f s t ∧ Earliest (old i) f s ∧
      ∀ j u v, SegmentHit (old j) f u v → i ≤ j := by
  classical
  let J := Finset.univ.filter (fun i => ∃ s t, SegmentHit (old i) f s t)
  obtain ⟨i,s,t,hi⟩ := hit
  have hn : J.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,t,hi⟩⟩
  let j := J.min' hn
  have hmem : j ∈ J := Finset.min'_mem .. 
  obtain ⟨a,b,hseg,first⟩ := has_earliest_contact (Finset.mem_filter.mp hmem).2
  exact ⟨j,a,b,hseg,first,fun k u v h => Finset.min'_le J k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,v,h⟩)⟩

#print axioms segment_mem_comparisons
#print axioms earliest_on_stack
end CWL.Geometry
