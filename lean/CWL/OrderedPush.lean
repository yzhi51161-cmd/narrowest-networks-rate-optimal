import CWL.ArcMerge

/-! The local push theorem retains the exact earliest/latest selection
predicate, rather than merely existential equality of the two endpoints. -/
noncomputable section
namespace CWL
open Set

structure EarliestLatest {E : Type*} (z : ℝ → E) (K D : Set ℝ) (c d : ℝ) : Prop where
  old_mem : c ∈ K
  new_mem : d ∈ D
  state_eq : z c = z d
  earliest : ∀ x ∈ K, ∀ y ∈ D, z x = z y → c ≤ x
  latest : ∀ y ∈ D, z c = z y → y ≤ d

theorem EarliestLatest.unique {E : Type*} {z : ℝ → E} {K D : Set ℝ}
    {c d c' d' : ℝ} (h : EarliestLatest z K D c d)
    (h' : EarliestLatest z K D c' d') : c = c' ∧ d = d' := by
  have hc : c=c' := le_antisymm
    (h.earliest c' h'.old_mem d' h'.new_mem h'.state_eq)
    (h'.earliest c h.old_mem d h.new_mem h.state_eq)
  subst c'
  exact ⟨rfl,le_antisymm (h'.latest d h.new_mem h.state_eq) (h.latest d' h'.new_mem h'.state_eq)⟩

theorem EarliestLatest.trim_unique {E : Type*} {z : ℝ → E} {K D : Set ℝ}
    {c d c' d' : ℝ} (h : EarliestLatest z K D c d)
    (h' : EarliestLatest z K D c' d') : trimTrace K D c d = trimTrace K D c' d' := by
  obtain ⟨rfl,rfl⟩ := h.unique h'
  rfl

theorem TraceStack.push_ordered {E : Type*} [TopologicalSpace E] [T2Space E]
    {z : ℝ → E} {H : Set ℝ} {s u v : ℝ} (hz : Continuous z)
    (S : TraceStack z H s u) (D : OrderedChunk z H u v) :
    ∃ (c d : ℝ) (T : TraceStack z H s v),
      c ∈ S.domain ∧ d ∈ D.domain ∧
      T.domain = trimTrace S.domain D.domain c d ∧
      T.original = S.original ∪ D.domain ∧
      T.spans = (c,d) :: S.spans ∧ EarliestLatest z S.domain D.domain c d := by
  obtain ⟨c,hc,d,hd,heq,hmin,hmax⟩ :=
    leastLatestHit z S.domain D.domain u hz S.compact D.compact S.last D.first
  have hcu := (S.ordered hc).2
  have hud := (D.ordered hd).1
  have hcd := hcu.trans hud
  have hs : s ≤ u := (S.ordered S.first).2
  have hv : u ≤ v := (D.ordered D.last).1
  have hD : InjOn z (D.domain \ (H ∪ badSpans S.spans)) ∨
      ∀ x ∈ D.domain, z x = z d := by
    rcases D.inj_or_constant with hinj | hconst
    · left
      apply hinj.mono
      intro x hx
      exact ⟨hx.1,fun h => hx.2 (Or.inl h)⟩
    · exact Or.inr (fun x hx => hconst x hx d hd)
  let T : TraceStack z H s v := {
    original := S.original ∪ D.domain
    domain := trimTrace S.domain D.domain c d
    compact := (S.compact.inter_right isClosed_Iic).union
      (D.compact.inter_right isClosed_Ici)
    ordered := by
      intro x hx
      rcases hx with hx | hx
      · exact ⟨(S.ordered hx.1).1,(S.ordered hx.1).2.trans hv⟩
      · exact ⟨hs.trans (D.ordered hx.1).1,(D.ordered hx.1).2⟩
    first := Or.inl ⟨S.first,(S.ordered hc).1⟩
    last := Or.inr ⟨D.last,(D.ordered hd).2⟩
    simple := trim_noReturn hcd S.simple D.simple
      (fun _ hx _ hy h => trim_cross heq hmin hmax hx hy h)
    spans := (c,d) :: S.spans
    span_ok := by
      intro ab hab
      rcases List.mem_cons.mp hab with h | h
      · subst ab; exact ⟨hcd,heq⟩
      · exact S.span_ok ab h
    span_inside := by
      intro ab hab
      rcases List.mem_cons.mp hab with h | h
      · subst ab
        exact ⟨⟨(S.ordered hc).1,hcu.trans hv⟩,⟨hs.trans hud,(D.ordered hd).2⟩⟩
      · obtain ⟨ha,hb⟩ := S.span_inside ab h
        exact ⟨⟨ha.1,ha.2.trans hv⟩,⟨hb.1,hb.2.trans hv⟩⟩
    retained_original := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl (S.retained_original hx.1)
      · exact Or.inr hx.1
    cover := by
      intro x hx
      rw [badSpans_cons]
      have Hcov := trim_cover (fun _ h => (S.ordered h).2)
        (fun _ h => (D.ordered h).1) hcu hud
      have hx' : x ∈ S.domain ∪ D.domain ∨ x ∈ badSpans S.spans := by
        rcases hx with hx | hx
        · rcases S.cover hx with hx | hx
          · exact Or.inl (Or.inl hx)
          · exact Or.inr hx
        · exact Or.inl (Or.inr hx)
      rcases hx' with hx | hx
      · rcases Hcov hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    inj_good := by
      rw [badSpans_cons]
      have he : H ∪ (Icc c d ∪ badSpans S.spans) =
          (H ∪ badSpans S.spans) ∪ Icc c d := by
        ext x; simp only [mem_union]; tauto
      rw [he]
      exact trim_good_injective hcd hc hd heq hmin hmax S.inj_good hD
  }
  exact ⟨c,d,T,hc,hd,rfl,rfl,rfl,⟨hc,hd,heq,hmin,hmax⟩⟩


/-- Coupled push keeps the exact contact rule and the actual chain witness.
The numerical contact is a unique original-input pair for these domains. -/
theorem TraceStack.push_geom_ordered {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E]
    {z : ℝ → E} {H : Set ℝ} {a b c : ℝ} {n : ℕ}
    (hz : Continuous z) (S : TraceStack z H a b)
    (C : GeoChain z a b S.domain n)
    (D : OrderedChunk z H b c) (G : GeoPiece z b c)
    (hgeo : D.domain = G.domain) :
    ∃ (p q : ℝ) (T : TraceStack z H a c) (m : ℕ),
      EarliestLatest z S.domain G.domain p q ∧
      T.domain = trimTrace S.domain G.domain p q ∧
      T.original = S.original ∪ D.domain ∧ T.spans = (p,q)::S.spans ∧
      m ≤ n+1 ∧ GeoChain z a c T.domain m := by
  obtain ⟨p,q,T,hp,hq,hdom,hOr,hsp,hord⟩ := S.push_ordered hz D
  rw [hgeo] at hord hdom hq
  obtain ⟨m,hm,Hchain⟩ := C.push G hp hq hord.state_eq
  exact ⟨p,q,T,m,hord,hdom,hOr,hsp,hm,by rw [hdom]; exact Hchain⟩

#print axioms EarliestLatest.unique
#print axioms TraceStack.push_geom_ordered
end CWL
