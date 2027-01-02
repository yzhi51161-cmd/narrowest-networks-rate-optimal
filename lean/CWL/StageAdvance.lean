import CWL.TraceBudget
import CWL.LoopStep

/-! Exactly converting a genuine local stack certificate into the global
original-input interval ledger, including all finite exceptional points. -/
noncomputable section
namespace CWL
open Set CW4

private def singletonSpans (s : Finset ℝ) : InputSpans :=
  s.toList.map fun x => (x,x)

private lemma singletonSpans_length (s : Finset ℝ) :
    (singletonSpans s).length = s.card := by simp [singletonSpans]

private lemma singletonSpans_union (s : Finset ℝ) :
    spanUnion (singletonSpans s) = ↑s := by
  ext x
  constructor
  · rintro ⟨ab,hab,hx⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hab
    have hxy : x = y := le_antisymm hx.2 hx.1
    rw [hxy]
    exact Finset.mem_toList.mp hy
  · intro hx
    refine ⟨(x,x),List.mem_map.mpr ⟨x,Finset.mem_toList.mpr hx,rfl⟩,le_rfl,le_rfl⟩

private lemma spanUnion_append_here (A B : InputSpans) :
    spanUnion (A++B) = spanUnion A ∪ spanUnion B := by
  ext x
  simp only [spanUnion,mem_setOf_eq,List.mem_append,mem_union]
  aesop

/-- All stack trims are charged as their equal-state endpoint spans;
the unique retained preimages of geometric exceptions are charged as
zero-length intervals. This step does not count the geometry events. -/
theorem stack_to_Prune (W : ℕ → Row 2) (j : ℕ) (oldBad : Set ℝ)
    (S : TraceStack (layerState W (j+1)) oldBad 0 1)
    (P : Finset (Vec 2)) :
    ∃ Q : PrunedLayer (layerState W (j+1)) S.original S.domain oldBad,
      Q.lost.length ≤ S.spans.length+P.card ∧
      ∀ x ∈ S.domain, x ∉ oldBad → x ∉ spanUnion Q.lost →
        layerState W (j+1) x ∉ P := by
  classical
  let z := layerState W (j+1)
  let D := S.domain \ (oldBad ∪ badSpans S.spans)
  obtain ⟨T,hT,hTcov⟩ := finite_exceptional_inputs z D S.inj_good P
  let U := T.filter (fun x => x ∈ seg)
  have hU : U.card ≤ P.card := (Finset.card_filter_le ..).trans hT
  let A := S.spans ++ singletonSpans U
  have hA : spanUnion A = badSpans S.spans ∪ ↑U := by
    rw [spanUnion_append_here,singletonSpans_union]
    rfl
  refine ⟨{
    lost := A
    valid := ?_
    cover := ?_
    inherited := S.retained_original
    survivors_injective := ?_
    },?_,?_⟩
  · intro ab hab
    change ab ∈ S.spans ++ singletonSpans U at hab
    rw [List.mem_append] at hab
    rcases hab with h|h
    · obtain ⟨ha,hb⟩ := S.span_inside ab h
      obtain ⟨hc,hd⟩ := S.span_ok ab h
      exact ⟨ha,hb,hc,hd⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      have hz : x ∈ seg := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
      exact ⟨hz,hz,le_rfl,rfl⟩
  · intro x hx
    rcases S.cover hx with h|h
    · exact Or.inl h
    · exact Or.inr (by rw [hA]; exact Or.inl h)
  · apply S.inj_good.mono
    intro x hx
    refine ⟨hx.1,?_⟩
    intro h
    rcases h with h|h
    · exact hx.2 (Or.inl h)
    · exact hx.2 (Or.inr (by rw [hA]; exact Or.inl h))
  · change A.length ≤ _
    simpa [A,List.length_append,singletonSpans_length] using Nat.add_le_add_left hU S.spans.length
  · intro x hx hxold hxA hp
    change x ∉ spanUnion A at hxA
    rw [hA] at hxA
    have hxD : x ∈ D := ⟨hx,fun h => h.elim hxold (fun h => hxA (Or.inl h))⟩
    have hxT := hTcov x hxD hp
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxT,S.ordered hx⟩
    exact hxA (Or.inr hxU)

#print axioms stack_to_Prune
end CWL
