import CWL.OrderedPush
import CWL.TaggedTrace

/-! Actual original-input stack chronicle. Every logged visit is a true
affine primitive, and every cut is the exact earliest/latest physical
intersection, not an arbitrary combinatorial crop. -/
noncomputable section
open Set CW4 CWL.Geometry
namespace CWL

structure GeoVisit {E : Type*} [AddCommGroup E] [Module ℝ E] (z : ℝ → E) where
  first : ℝ
  last : ℝ
  piece : GeoPiece z first last
  oldCut : ℝ
  newCut : ℝ

/-- Chronological finite replay of actual compact-domain stack operations. -/
inductive PushChronicle {E : Type*} [AddCommGroup E] [Module ℝ E] (z : ℝ → E) :
    ℝ → Set ℝ → List (GeoVisit z) → ℝ → Set ℝ → Prop
  | nil (a : ℝ) (K : Set ℝ) : PushChronicle z a K [] a K
  | cons {K K' : Set ℝ} {b : ℝ} {visits : List (GeoVisit z)}
      (V : GeoVisit z)
      (H : EarliestLatest z K V.piece.domain V.oldCut V.newCut)
      (T : PushChronicle z V.last (trimTrace K V.piece.domain V.oldCut V.newCut) visits b K') :
      PushChronicle z V.first K (V::visits) b K'

theorem PushChronicle.append {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b c : ℝ} {K D F : Set ℝ}
    {vs ws : List (GeoVisit z)}
    (A : PushChronicle z a K vs b D) (B : PushChronicle z b D ws c F) :
    PushChronicle z a K (vs++ws) c F := by
  induction A with
  | nil => exact B
  | cons V he T ih => exact .cons V he (ih B)

/-- Actual logged cuts replay into genuine source-tagged compact pieces.
Fresh source labels are chronological visit indices. -/
theorem PushChronicle.replayTagged {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} {K D : Set ℝ} {vs : List (GeoVisit z)}
    (V : PushChronicle z a K vs b D) :
    ∀ {s : ℝ} {n : ℕ} {ps : List Piece} {orig : ℕ→Set ℝ},
      TaggedTrace z orig s a K ps → Chronological n ps →
      (∀ j : ℕ, ∀ hj : j < vs.length, orig (n+j) = (vs.get ⟨j,hj⟩).piece.domain) →
      ∃ qs, TaggedTrace z orig s b D qs ∧ Chronological (n+vs.length) qs := by
  induction V with
  | nil a K =>
    intro s n ps orig H C _
    exact ⟨ps,H,by simpa using C⟩
  | @cons K K' b vs V he T ih =>
    intro s n ps orig H C ho
    have hdom : V.piece.domain = orig n := (by
      simpa using ho 0 (by simp) : orig n = V.piece.domain).symm
    obtain ⟨rs,R,hr⟩ := H.push_unique_source C V.piece hdom he.old_mem he.new_mem he.state_eq
    have htail (j : ℕ) (hj : j<vs.length) :
        orig ((n+1)+j) = (vs.get ⟨j,hj⟩).piece.domain := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ho (j+1) (by simp; omega)
    obtain ⟨qs,Q,hq⟩ := ih R hr htail
    exact ⟨qs,Q,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hq⟩

/-- One actual push with its exactly selected intersection and explicit
compact primitive geometry contributes one item to the finite chronicle. -/
theorem TraceStack.push_logged {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E]
    {z : ℝ → E} {H : Set ℝ} {a b c : ℝ} {n : ℕ}
    (hz : Continuous z) (S : TraceStack z H a b)
    (C : GeoChain z a b S.domain n)
    (D : OrderedChunk z H b c) (G : GeoPiece z b c)
    (hgeo : D.domain = G.domain) :
    ∃ (T : TraceStack z H a c) (m : ℕ) (visits : List (GeoVisit z)),
      T.original = S.original ∪ D.domain ∧ T.spans.length = S.spans.length+1 ∧
      m ≤ n+1 ∧ GeoChain z a c T.domain m ∧
      PushChronicle z b S.domain visits c T.domain ∧ visits.length = 1 := by
  obtain ⟨p,q,T,m,he,hdom,hOr,hsp,hm,Hchain⟩ :=
    S.push_geom_ordered hz C D G hgeo
  let V : GeoVisit z := ⟨b,c,G,p,q⟩
  refine ⟨T,m,[V],hOr,by simp [hsp],hm,Hchain,?_,rfl⟩
  rw [hdom]
  exact .cons V he (.nil _ _)


theorem GeoPiece.push_relu_logged {z g : ℝ → Fin 2 → ℝ} {H : Set ℝ}
    {a b s : ℝ} {n : ℕ} (P : GeoPiece z a b)
    (hw : Continuous (fun x i => max (g x i) 0))
    (S : TraceStack (fun x i => max (g x i) 0) H s a)
    (C : GeoChain (fun x i => max (g x i) 0) s a S.domain n)
    (q w : Fin 2 → ℝ)
    (hg : ∀ x ∈ P.domain, g x = q + P.τ x • w)
    (hi : InjOn z (P.domain \ H)) :
    ∃ (T : TraceStack (fun x i => max (g x i) 0) H s b) (m : ℕ)
      (visits : List (GeoVisit (fun x i => max (g x i) 0))),
      T.original = S.original ∪ P.domain ∧ T.spans.length = S.spans.length+3 ∧
      m ≤ n+3 ∧ GeoChain (fun x i => max (g x i) 0) s b T.domain m ∧
      PushChronicle (fun x i => max (g x i) 0) a S.domain visits b T.domain ∧ visits.length=3 := by
  let g₀ := fun x => q 0 + P.τ x*w 0
  let g₁ := fun x => q 1 + P.τ x*w 1
  obtain ⟨r,hr,h0,h0'⟩ : ∃ r ∈ P.domain, GateUniform g₀ (P.domain ∩ Iic r) ∧
      GateUniform g₀ (P.domain ∩ Ici r) := by
    simpa only [g₀,mul_comm] using affine_trace_gate_cut P.τ P.domain a b
      (q 0) (w 0) P.ordered P.first P.last P.mono P.filled
  obtain ⟨t,ht,h1,h1'⟩ : ∃ t ∈ P.domain, GateUniform g₁ (P.domain ∩ Iic t) ∧
      GateUniform g₁ (P.domain ∩ Ici t) := by
    simpa only [g₁,mul_comm] using affine_trace_gate_cut P.τ P.domain a b
      (q 1) (w 1) P.ordered P.first P.last P.mono P.filled
  obtain ⟨c,hc,d,hd,hac,hcd,hdb,hleft,hmiddle,hright⟩ :=
    two_gate_split P.ordered hr ht h0 h0' h1 h1'
  have hall {U : Set ℝ} (h₀ : GateUniform g₀ U) (h₁ : GateUniform g₁ U) :
      ∀ i : Fin 2, GateUniform (fun x => q i+P.τ x*w i) U := by
    intro i; fin_cases i
    · exact h₀
    · exact h₁
  obtain ⟨G₁,D₁,hG₁,hD₁⟩ := P.uniform_relu H P.first hc hac q w hg hi
    (hall hleft.1 hleft.2)
  obtain ⟨G₂,D₂,hG₂,hD₂⟩ := P.uniform_relu H hc hd hcd q w hg hi
    (hall hmiddle.1 hmiddle.2)
  obtain ⟨G₃,D₃,hG₃,hD₃⟩ := P.uniform_relu H hd P.last hdb q w hg hi
    (hall hright.1 hright.2)
  obtain ⟨S₁,n₁,vs₁,hO₁,hN₁,hm₁,hC₁,hL₁,hLen₁⟩ := S.push_logged hw C D₁ G₁ hD₁
  obtain ⟨S₂,n₂,vs₂,hO₂,hN₂,hm₂,hC₂,hL₂,hLen₂⟩ := S₁.push_logged hw hC₁ D₂ G₂ hD₂
  obtain ⟨S₃,n₃,vs₃,hO₃,hN₃,hm₃,hC₃,hL₃,hLen₃⟩ := S₂.push_logged hw hC₂ D₃ G₃ hD₃
  refine ⟨S₃,n₃,(vs₁++vs₂)++vs₃,?_,by omega,by omega,hC₃,(hL₁.append hL₂).append hL₃,by simp [hLen₁,hLen₂,hLen₃]⟩
  rw [hO₃,hO₂,hO₁,hD₁,hD₂,hD₃,hG₁,hG₂,hG₃]
  ext x
  simp only [mem_union,mem_inter_iff,mem_Icc]
  constructor
  · rintro (((h|h)|h)|h)
    · exact Or.inl h
    · exact Or.inr h.1
    · exact Or.inr h.1
    · exact Or.inr h.1
  · rintro (h|h)
    · exact Or.inl (Or.inl (Or.inl h))
    · have hxa := (P.ordered h).1
      have hxb := (P.ordered h).2
      by_cases hxc : x ≤ c
      · exact Or.inl (Or.inl (Or.inr ⟨h,hxa,hxc⟩))
      by_cases hxd : x ≤ d
      · exact Or.inl (Or.inr ⟨h,le_of_not_ge hxc,hxd⟩)
      · exact Or.inr ⟨h,le_of_not_ge hxd,hxb⟩


theorem GeoChain.map_push_logged {z : ℝ → Fin 2 → ℝ} {a b : ℝ}
    {K H : Set ℝ} {n : ℕ} (C : GeoChain z a b K n)
    (A : Fin 2 → Fin 2 → ℝ) (bias : Fin 2 → ℝ)
    (hz : Continuous (fun x => reluTwo A bias (z x)))
    (hi : InjOn z (K \ H)) :
    ∀ {s : ℝ} (S : TraceStack (fun x => reluTwo A bias (z x)) H s a)
      {m : ℕ} (G : GeoChain (fun x => reluTwo A bias (z x)) s a S.domain m),
      ∃ (T : TraceStack (fun x => reluTwo A bias (z x)) H s b) (m' : ℕ)
        (visits : List (GeoVisit (fun x => reluTwo A bias (z x)))),
        T.original = S.original ∪ K ∧ T.spans.length ≤ S.spans.length+4*n ∧
        m' ≤ m+4*n ∧ GeoChain (fun x => reluTwo A bias (z x)) s b T.domain m' ∧
        PushChronicle (fun x => reluTwo A bias (z x)) a S.domain visits b T.domain ∧ visits.length≤4*n := by
  let w := fun x => reluTwo A bias (z x)
  induction C with
  | single P =>
    intro s S m G
    obtain ⟨T,n',vs,hO,hN,hm,hG,hL,hLen⟩ := P.push_relu_logged hz S G
      (gateTwo A bias P.base) (gateTwo A 0 P.dir) (gateTwo_affine_on P A bias) hi
    exact ⟨T,n',vs,hO,by omega,by omega,hG,hL,by omega⟩
  | @cons a b c d K n P hbc hglue C ih =>
    intro s S m G
    have hiP : InjOn z (P.domain \ H) := hi.mono (by
      intro x hx; exact ⟨Or.inl hx.1,hx.2⟩)
    have hiK : InjOn z (K \ H) := hi.mono (by
      intro x hx; exact ⟨Or.inr hx.1,hx.2⟩)
    obtain ⟨S₁,m₁,vs₁,hO₁,hN₁,hm₁,hG₁,hL₁,hLen₁⟩ := P.push_relu_logged hz S G
      (gateTwo A bias P.base) (gateTwo A 0 P.dir) (gateTwo_affine_on P A bias) hiP
    have hg : w b = w c := congrArg (reluTwo A bias) hglue
    let Q := GeoPiece.gap w hbc hg
    let D := GeoPiece.gapChunk w H hbc hg
    obtain ⟨S₂,m₂,vs₂,hO₂,hN₂,hm₂,hG₂,hL₂,hLen₂⟩ := S₁.push_logged hz hG₁ D Q rfl
    obtain ⟨S₃,m₃,vs₃,hO₃,hN₃,hm₃,hG₃,hL₃,hLen₃⟩ := ih hiK S₂ hG₂
    change List (GeoVisit (fun x => reluTwo A bias (z x))) at vs₁ vs₂
    refine ⟨S₃,m₃,(vs₁++vs₂)++vs₃,?_,by omega,by omega,hG₃,(hL₁.append hL₂).append hL₃,by simp [hLen₁,hLen₂]; omega⟩
    have hD : D.domain = {b,c} := rfl
    rw [hO₃,hO₂,hO₁,hD]
    ext x
    simp only [mem_union,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro (((h|h)|(h|h))|h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl (h.symm ▸ P.last))
      · exact Or.inr (Or.inr (h.symm ▸ C.ordered.2.1))
      · exact Or.inr (Or.inr h)
    · rintro (h|(h|h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h


theorem GeoChain.map_layer_logged {z : ℝ → Fin 2 → ℝ} {a b : ℝ}
    {K H : Set ℝ} {n : ℕ} (C : GeoChain z a b K n)
    (A : Fin 2 → Fin 2 → ℝ) (bias : Fin 2 → ℝ)
    (hz : Continuous (fun x => reluTwo A bias (z x)))
    (hi : InjOn z (K \ H)) :
    ∃ (T : TraceStack (fun x => reluTwo A bias (z x)) H a b) (m' : ℕ)
      (visits : List (GeoVisit (fun x => reluTwo A bias (z x)))),
      T.original = K ∧ T.spans.length ≤ 4*n ∧
      m' ≤ 1+4*n ∧ GeoChain (fun x => reluTwo A bias (z x)) a b T.domain m' ∧
      PushChronicle (fun x => reluTwo A bias (z x)) a {a} visits b T.domain ∧ visits.length≤4*n := by
  let w := fun x => reluTwo A bias (z x)
  let S := initialStack w H a
  have G : GeoChain w a a S.domain 1 := .single (GeoPiece.point w a)
  obtain ⟨T,m',vs,hO,hN,hm,hG,hL,hLen⟩ := C.map_push_logged A bias hz hi S G
  refine ⟨T,m',vs,?_,by simpa [S,initialStack] using hN,hm,hG,hL,hLen⟩
  rw [hO]
  exact union_eq_right.mpr (singleton_subset_iff.mpr C.ordered.2.1)


end CWL
#print axioms CWL.PushChronicle.replayTagged
#print axioms CWL.GeoChain.map_layer_logged
