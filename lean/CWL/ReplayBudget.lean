import CWL.StackAdvanceFamily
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
theorem stack_to_Prune_linked (W : ℕ → Row 2) (j : ℕ) (oldBad : Set ℝ)
    (S : TraceStack (layerState W (j+1)) oldBad 0 1)
    (P : Finset (Vec 2)) :
    ∃ Q : PrunedLayer (layerState W (j+1)) S.original S.domain oldBad,
      Q.lost.length ≤ S.spans.length+P.card ∧
      badSpans S.spans ⊆ spanUnion Q.lost ∧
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
    },?_,?_,?_⟩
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
  · intro x hx
    change x ∈ spanUnion A
    rw [hA]
    exact Or.inl hx
  · intro x hx hxold hxA hp
    change x ∉ spanUnion A at hxA
    rw [hA] at hxA
    have hxD : x ∈ D := ⟨hx,fun h => h.elim hxold (fun h => hxA (Or.inl h))⟩
    have hxT := hTcov x hxD hp
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxT,S.ordered hx⟩
    exact hxA (Or.inr hxU)


/-- Global refinement keeps the exact old stack spans in its bad list.
In particular a geometric history may use the actual push chronology and
every globally surviving input avoids its closed erasures. -/
theorem extend_with_stack_linked {W : ℕ → Row 2} {j C : ℕ}
    (F : TraceFamily W j C)
    (S : TraceStack (layerState W (j+1)) (spanUnion (erasedInputs F.lost j)) 0 1)
    (hO : S.original = F.retained j)
    (P : Finset (Vec 2))
    (hCount : S.spans.length+P.card ≤ C*(j+1)^2) :
    ∃ T : TraceFamily W (j+1) C,
      T.retained (j+1) = S.domain ∧
      (∀ k ≤ j, T.retained k = F.retained k) ∧
      badSpans S.spans ⊆ spanUnion (erasedInputs T.lost (j+1)) ∧
      (∀ x, traceGood T x → traceGood F x ∧
        x ∉ badSpans S.spans ∧ layerState W (j+1) x ∉ P) := by
  have H := stack_to_Prune_linked W j (spanUnion (erasedInputs F.lost j)) S P
  rw [hO] at H
  obtain ⟨Q,hQ,hSpan,hAvoid⟩ := H
  let T := F.extend S.domain Q (hQ.trans hCount)
  have hBad : badSpans S.spans ⊆ spanUnion (erasedInputs T.lost (j+1)) := by
    change badSpans S.spans ⊆ spanUnion (erasedInputs (F.extend S.domain Q (hQ.trans hCount)).lost (j+1))
    rw [extend_latest_bad]
    exact hSpan.trans subset_union_right
  refine ⟨T,extend_latest_retained ..,fun k hk => extend_previous_retained hk ..,hBad,?_⟩
  intro x hx
  have hxD := traceGood_retained T (j+1) le_rfl hx
  dsimp only [T] at hxD
  rw [extend_latest_retained] at hxD
  have hxBad := hx.2
  change x ∉ spanUnion (erasedInputs (F.extend S.domain Q (hQ.trans hCount)).lost (j+1)) at hxBad
  rw [extend_latest_bad] at hxBad
  refine ⟨⟨hx.1,fun h => hxBad (Or.inl h)⟩,fun h => hx.2 (hBad h),?_⟩
  exact hAvoid x hxD (fun h => hxBad (Or.inl h)) (fun h => hxBad (Or.inr h))

#print axioms extend_with_stack_linked
end CWL
