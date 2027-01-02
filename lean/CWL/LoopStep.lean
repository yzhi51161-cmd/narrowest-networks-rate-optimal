import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Earliest-intersection loop erasure using original inputs, including missing
intervals from previous layers. The retained domain is compact; equal endpoint
states identify pre-existing gaps. No geometric simplicity/counting axiom. -/
noncomputable section
open Set
namespace CWL

/-- Along an ordered retained trace a repeated state cannot enclose a
different retained state. This permits the two representatives of a skipped
interval and constant primitive pieces. -/
def NoReturn {E : Type*} (z : ℝ → E) (K : Set ℝ) : Prop :=
  ∀ ⦃a b t : ℝ⦄, a ∈ K → b ∈ K → t ∈ K → a ≤ t → t ≤ b →
    z a = z b → z t = z a

theorem noReturn_mono {E : Type*} {z : ℝ → E} {s t : Set ℝ}
    (h : NoReturn z t) (hst : s ⊆ t) : NoReturn z s :=
  by
    intro a b x ha hb hx hat htb hab
    exact h (hst ha) (hst hb) (hst hx) hat htb hab

/-- A monotone traversal of an affine segment is nonreturning even if
the segment is constant, e.g. on a ReLU rank-collapse branch. -/
theorem NoReturn.of_monotone_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set ℝ) (τ : ℝ → ℝ) (p v : E)
    (hτ : MonotoneOn τ s) : NoReturn (fun x => p + τ x • v) s := by
  intro a b t ha hb ht hat htb hab
  by_cases hv : v = 0
  · simp [hv]
  have h : τ a • v = τ b • v := add_left_cancel hab
  have hab' : τ a = τ b := by
    have hh : (τ a - τ b) • v = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hv)
  have hat' := hτ ha ht hat
  have htb' := hτ ht hb htb
  change p + τ t • v = p + τ a • v
  rw [show τ t = τ a by linarith]

/-- Retain the old prefix through c and the incoming suffix from d. -/
def trimTrace (K D : Set ℝ) (c d : ℝ) : Set ℝ :=
  (K ∩ Iic c) ∪ (D ∩ Ici d)

/-- For an append to a compact old trace, pick the earliest old input whose
state is in the incoming trace and the latest matching incoming input.
Works for collinear overlaps and zero-length / constant images as well. -/
theorem leastLatestHit {E : Type*} [TopologicalSpace E] [T2Space E]
    (z : ℝ → E) (K D : Set ℝ) (u : ℝ)
    (hz : Continuous z) (hK : IsCompact K) (hD : IsCompact D)
    (huK : u ∈ K) (huD : u ∈ D) :
    ∃ c ∈ K, ∃ d ∈ D, z c = z d ∧
      (∀ x ∈ K, ∀ y ∈ D, z x = z y → c ≤ x) ∧
      (∀ y ∈ D, z c = z y → y ≤ d) := by
  let H := K ∩ z ⁻¹' (z '' D)
  have hH : IsCompact H := hK.inter_right ((hD.image hz).isClosed.preimage hz)
  have hu : u ∈ H := ⟨huK,⟨u,huD,rfl⟩⟩
  obtain ⟨c,hc,hmin⟩ := hH.exists_isMinOn ⟨u,hu⟩ continuous_id.continuousOn
  have hck : c ∈ K := hc.1
  obtain ⟨e,he,heq⟩ := hc.2
  let Q := D ∩ z ⁻¹' ({z c} : Set E)
  have hQ : IsCompact Q := hD.inter_right (isClosed_singleton.preimage hz)
  have heQ : e ∈ Q := ⟨he,heq⟩
  obtain ⟨d,hd,hmax⟩ := hQ.exists_isMaxOn ⟨e,heQ⟩ continuous_id.continuousOn
  refine ⟨c,hck,d,hd.1,hd.2.symm,?_,?_⟩
  · intro x hx y hy hexy
    exact hmin ⟨hx,⟨y,hy,hexy.symm⟩⟩
  · intro y hy hecy
    exact hmax ⟨hy,hecy.symm⟩

/-- A trim leaves nothing out of the old and incoming domains except
possibly points in the single recorded original-input deletion span. -/
theorem trim_cover {K D : Set ℝ} {c u d : ℝ}
    (hK : K ⊆ Iic u) (hD : D ⊆ Ici u)
    (hcu : c ≤ u) (hud : u ≤ d) :
    K ∪ D ⊆ trimTrace K D c d ∪ Icc c d := by
  intro x hx
  rcases hx with hx | hx
  · by_cases h : x ≤ c
    · exact Or.inl (Or.inl ⟨hx,h⟩)
    · exact Or.inr ⟨le_of_lt (lt_of_not_ge h),le_trans (hK hx) hud⟩
  · by_cases h : d ≤ x
    · exact Or.inl (Or.inr ⟨hx,h⟩)
    · exact Or.inr ⟨le_trans hcu (hD hx),le_of_lt (lt_of_not_ge h)⟩

/-- After earliest/latest trimming, the only possible cross-pair of equal
states is exactly the two representatives of the newly removed loop. -/
theorem trim_cross {E : Type*} {z : ℝ → E} {K D : Set ℝ} {c d : ℝ}
    (heq : z c = z d)
    (hmin : ∀ x ∈ K, ∀ y ∈ D, z x = z y → c ≤ x)
    (hmax : ∀ y ∈ D, z c = z y → y ≤ d)
    {x y : ℝ} (hx : x ∈ K ∩ Iic c) (hy : y ∈ D ∩ Ici d)
    (hxy : z x = z y) : x = c ∧ y = d := by
  have hxc := le_antisymm hx.2 (hmin x hx.1 y hy.1 hxy)
  exact ⟨hxc,le_antisymm (hmax y hy.1 (by rwa [←hxc])) hy.2⟩

theorem trim_noReturn {E : Type*} {z : ℝ → E} {K D : Set ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hK : NoReturn z K) (hD : NoReturn z D)
    (hcross : ∀ x ∈ K ∩ Iic c, ∀ y ∈ D ∩ Ici d, z x = z y →
        x = c ∧ y = d) : NoReturn z (trimTrace K D c d) := by
  intro a b t ha hb ht hat htb hab
  by_cases h : t = a
  · rw [h]
  by_cases h' : t = b
  · rw [h']; exact hab.symm
  have hat' : a < t := lt_of_le_of_ne hat (Ne.symm h)
  have htb' : t < b := lt_of_le_of_ne htb h'
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · rcases ht with ht|ht
    · exact hK ha.1 hb.1 ht.1 hat htb hab
    · exfalso
      exact not_lt_of_ge (le_trans hb.2 (le_trans hcd ht.2)) htb'
  · obtain ⟨hac,hbd⟩ := hcross a ha b hb hab
    rcases ht with ht|ht
    · exfalso; rw [hac] at hat'; exact not_lt_of_ge ht.2 hat'
    · exfalso; rw [hbd] at htb'; exact not_lt_of_ge ht.2 htb'
  · exfalso
    exact not_lt_of_ge (le_trans hb.2 (le_trans hcd ha.2))
      (lt_trans hat' htb')
  · rcases ht with ht|ht
    · exfalso
      exact not_lt_of_ge (le_trans ht.2 (le_trans hcd ha.2)) hat'
    · exact hD ha.1 hb.1 ht.1 hat htb hab

/-- Points retained outside the closed deletion spans are injective, as
long as a new primitive piece is injective there or altogether constant.
In the latter case its entire traversal is absorbed into the new deletion. -/
theorem trim_good_injective {E : Type*} {z : ℝ → E}
    {K D H : Set ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hc : c ∈ K) (hd : d ∈ D)
    (heq : z c = z d)
    (hmin : ∀ x ∈ K, ∀ y ∈ D, z x = z y → c ≤ x)
    (hmax : ∀ y ∈ D, z c = z y → y ≤ d)
    (hK : InjOn z (K \ H))
    (hD : InjOn z (D \ H) ∨ ∀ x ∈ D, z x = z d) :
    InjOn z (trimTrace K D c d \ (H ∪ Icc c d)) := by
  intro x hx y hy hxy
  have hxc : x ≠ c := by
    intro he
    apply hx.2
    exact Or.inr (by rw [he]; exact ⟨le_rfl,hcd⟩)
  have hxd : x ≠ d := by
    intro he
    apply hx.2
    exact Or.inr (by rw [he]; exact ⟨hcd,le_rfl⟩)
  have hyc : y ≠ c := by
    intro he
    apply hy.2
    exact Or.inr (by rw [he]; exact ⟨le_rfl,hcd⟩)
  have hyd : y ≠ d := by
    intro he
    apply hy.2
    exact Or.inr (by rw [he]; exact ⟨hcd,le_rfl⟩)
  have hxH : x ∉ H := fun h => hx.2 (Or.inl h)
  have hyH : y ∉ H := fun h => hy.2 (Or.inl h)
  rcases hx.1 with hx|hx <;> rcases hy.1 with hy|hy
  · exact hK ⟨hx.1,hxH⟩ ⟨hy.1,hyH⟩ hxy
  · exact False.elim (hxc (trim_cross heq hmin hmax hx hy hxy).1)
  · exact False.elim (hyc (trim_cross heq hmin hmax hy hx hxy.symm).1)
  · rcases hD with hinj|hconst
    · exact hinj ⟨hx.1,hxH⟩ ⟨hy.1,hyH⟩ hxy
    · have he : z c = z x := heq.trans (hconst x hx.1).symm
      exact False.elim (hxd (le_antisymm (hmax x hx.1 he) hx.2))


/-- Closed deletion spans cover removed points (including the two boundary
representatives). No requirement of mutually disjoint spans. -/
def badSpans (spans : List (ℝ × ℝ)) : Set ℝ :=
  { x | ∃ ab ∈ spans, x ∈ Icc ab.1 ab.2 }

theorem badSpans_nil : badSpans [] = ∅ := by ext x; simp [badSpans]

theorem badSpans_cons (ab : ℝ × ℝ) (spans : List (ℝ × ℝ)) :
    badSpans (ab :: spans) = Icc ab.1 ab.2 ∪ badSpans spans := by
  ext x
  simp [badSpans, List.mem_cons]

/-- One primitive incoming traversal; its original parameter domain can
have gaps due to earlier layer erasures. The coordinate map on it is
nonreturning and either injective off the old bad set or constant. -/
structure OrderedChunk {E : Type*} (z : ℝ → E) (oldBad : Set ℝ)
    (u v : ℝ) where
  domain : Set ℝ
  compact : IsCompact domain
  ordered : domain ⊆ Icc u v
  first : u ∈ domain
  last : v ∈ domain
  simple : NoReturn z domain
  inj_or_constant : InjOn z (domain \ oldBad) ∨
    ∀ x ∈ domain, ∀ y ∈ domain, z x = z y

/-- A stack of retained original inputs and a complete list of erasures
performed in this layer. Past bad inputs are kept separate. -/
structure TraceStack {E : Type*} (z : ℝ → E) (oldBad : Set ℝ)
    (u v : ℝ) where
  original : Set ℝ
  domain : Set ℝ
  compact : IsCompact domain
  ordered : domain ⊆ Icc u v
  first : u ∈ domain
  last : v ∈ domain
  simple : NoReturn z domain
  spans : List (ℝ × ℝ)
  span_ok : ∀ ab ∈ spans, ab.1 ≤ ab.2 ∧ z ab.1 = z ab.2
  span_inside : ∀ ab ∈ spans, ab.1 ∈ Icc u v ∧ ab.2 ∈ Icc u v
  retained_original : domain ⊆ original
  cover : original ⊆ domain ∪ badSpans spans
  inj_good : InjOn z (domain \ (oldBad ∪ badSpans spans))

def initialStack {E : Type*} (z : ℝ → E) (H : Set ℝ) (u : ℝ) :
    TraceStack z H u u where
  original := {u}
  domain := {u}
  compact := isCompact_singleton
  ordered := by simp
  first := by simp
  last := by simp
  simple := by
    intro a b t ha hb ht hat htb hab
    have he : t = a := (mem_singleton_iff.mp ht).trans (mem_singleton_iff.mp ha).symm
    rw [he]
  spans := []
  span_ok := by simp
  span_inside := by simp
  retained_original := Subset.rfl
  cover := by simp [badSpans_nil]
  inj_good := by
    intro a ha b hb hab
    exact (mem_singleton_iff.mp ha.1).trans (mem_singleton_iff.mp hb.1).symm

/-- One actual compact stack push produces at most one deleted interval.
Here zero-width intervals are also recorded so the count is exact. -/
theorem TraceStack.push {E : Type*} [TopologicalSpace E] [T2Space E]
    {z : ℝ → E} {H : Set ℝ} {s u v : ℝ} (hz : Continuous z)
    (S : TraceStack z H s u) (D : OrderedChunk z H u v) :
    ∃ (c d : ℝ) (T : TraceStack z H s v),
      c ∈ S.domain ∧ d ∈ D.domain ∧
      T.domain = trimTrace S.domain D.domain c d ∧
      T.original = S.original ∪ D.domain ∧
      T.spans = (c,d) :: S.spans := by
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
  exact ⟨c,d,T,hc,hd,rfl,rfl,rfl⟩

/-- Whole-layer iteration over finitely many primitive image pieces.
The exact budget is one span per piece, not one per raw network linear
region. The hypothesis on each primitive chunk is its geometric
description, not the desired loop-erasure conclusion. -/
theorem erase_orderedChunks {E : Type*} [TopologicalSpace E] [T2Space E]
    (z : ℝ → E) (H : Set ℝ) (hz : Continuous z)
    (u : ℕ → ℝ) (D : ∀ j : ℕ, OrderedChunk z H (u j) (u (j+1))) :
    ∀ n : ℕ, ∃ S : TraceStack z H (u 0) (u n),
      S.spans.length = n ∧ S.original = {x | x = u 0 ∨ ∃ j < n, x ∈ (D j).domain} := by
  intro n
  induction n with
  | zero => exact ⟨initialStack z H _,rfl,by ext x; simp [initialStack]⟩
  | succ n ih =>
    obtain ⟨S,hS,hO⟩ := ih
    obtain ⟨c,d,T,hc,hd,hdom,hOr,hspan⟩ := S.push hz (D n)
    refine ⟨T,by simp [hspan,hS],?_⟩
    rw [hOr,hO]
    ext x
    simp only [mem_union,mem_setOf_eq]
    constructor
    · rintro ((h | ⟨j,hj,hm⟩) | hm)
      · exact Or.inl h
      · exact Or.inr ⟨j,Nat.lt_succ_of_lt hj,hm⟩
      · exact Or.inr ⟨n,Nat.lt_succ_self _,hm⟩
    · rintro (h | ⟨j,hj,hm⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact Or.inl (Or.inr ⟨j,h,hm⟩)
        · exact Or.inr hm

/-- If equal true states have original inputs separated by at most δ, the
total length charged by a whole-layer erasure is at most nδ. -/
theorem total_span_length {E : Type*} (z : ℝ → E) (spans : List (ℝ × ℝ))
    (A : Set ℝ) (δ : ℝ) (h : ∀ ab ∈ spans, ab.1 ≤ ab.2 ∧ z ab.1 = z ab.2)
    (hA : ∀ ab ∈ spans, ab.1 ∈ A ∧ ab.2 ∈ A)
    (hfiber : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → z a = z b → b-a ≤ δ) :
    (spans.map (fun ab => ab.2-ab.1)).sum ≤ (spans.length : ℝ)*δ := by
  induction spans with
  | nil => simp
  | cons ab tail ih =>
    have hab := h ab (by simp)
    have habA := hA ab (by simp)
    have htail := ih (fun x hx => h x (by simp [hx])) (fun x hx => hA x (by simp [hx]))
    have hlen := hfiber ab.1 habA.1 ab.2 habA.2 hab.1 hab.2
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith



/-- Monotone scalar coordinate with no missing intermediate values along
the retained traversal, even when earlier loops have removed input spans. -/
def FillsBetween (τ : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a ≤ b → ∀ t ∈ Icc (τ a) (τ b),
    ∃ x ∈ D ∩ Icc a b, τ x = t

/-- A clipped piece still traces its entire affine image segment, not only
a finite set of representative vertices. -/
theorem affine_trace_clip_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {τ : ℝ → ℝ} {D : Set ℝ} {p v : E}
    (hm : MonotoneOn τ D) (hf : FillsBetween τ D)
    (hz : ∀ x ∈ D, z x = p + τ x • v)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
    z '' (D ∩ Icc a b) = (fun t => p + t • v) '' Icc (τ a) (τ b) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨τ x,⟨hm ha hx.1 hx.2.1,hm hx.1 hb hx.2.2⟩,(hz x hx.1).symm⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨x,hx,hxt⟩ := hf a ha b hb hab t ht
    exact ⟨x,hx,by rw [hz x hx.1,hxt]⟩

/-- Mapping an ordered affine piece preserves the primitive-piece
hypotheses. Its transverse direction may collapse to zero. -/
theorem affine_piece_of_injective {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (z : ℝ → E) (w : ℝ → F) (D H : Set ℝ) (τ : ℝ → ℝ)
    (p v : E) (q d : F)
    (hm : MonotoneOn τ D) (hz : ∀ x ∈ D, z x = p + τ x • v)
    (hw : ∀ x ∈ D, w x = q + τ x • d)
    (hi : InjOn z (D \ H)) :
    NoReturn w D ∧ (InjOn w (D \ H) ∨ ∀ x ∈ D, ∀ y ∈ D, w x = w y) := by
  refine ⟨?_,?_⟩
  · intro a b t ha hb ht hat htb hab
    have hab' : q + τ a • d = q + τ b • d := by rwa [←hw a ha,←hw b hb]
    have Hn := NoReturn.of_monotone_affine D τ q d hm ha hb ht hat htb hab'
    change q + τ t • d = q + τ a • d at Hn
    rwa [←hw t ht,←hw a ha] at Hn
  · by_cases h : d = 0
    · right; intro x hx y hy; simp [hw x hx,hw y hy,h]
    · left; intro x hx y hy hxy
      have he : τ x • d = τ y • d := add_left_cancel (by rwa [←hw x hx.1,←hw y hy.1])
      have he' : (τ x-τ y) • d = 0 := by rw [sub_smul,he,sub_self]
      have het : τ x = τ y := sub_eq_zero.mp ((smul_eq_zero.mp he').resolve_right h)
      exact hi hx hy (by simp [hz x hx.1,hz y hy.1,het])

/-- Gates that are identically zero count as either sign on a geometric
piece; both corresponding affine branch formulae agree at zero. -/
def GateUniform (g : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ x ∈ s, 0 ≤ g x) ∨ (∀ x ∈ s, g x ≤ 0)

theorem GateUniform.mono {g : ℝ → ℝ} {s t : Set ℝ}
    (h : GateUniform g t) (hst : s ⊆ t) : GateUniform g s :=
  h.elim (fun h' => Or.inl fun x hx => h' x (hst hx))
    (fun h' => Or.inr fun x hx => h' x (hst hx))

theorem gateUniform_neg (g : ℝ → ℝ) (s : Set ℝ) :
    GateUniform (fun x => - g x) s ↔ GateUniform g s := by
  unfold GateUniform
  simp only [neg_nonneg,neg_nonpos]
  tauto

/-- One scalar monotone gate cuts a retained affine traversal in at most
two sign-uniform domains. No crossing assumption for a zero slope. -/
theorem monotone_gate_cut {D : Set ℝ} {u v : ℝ} (g : ℝ → ℝ)
    (hD : D ⊆ Icc u v) (hu : u ∈ D) (hv : v ∈ D) (hg : MonotoneOn g D)
    (hzero : g u < 0 → 0 < g v → ∃ c ∈ D, g c = 0) :
    ∃ c ∈ D, GateUniform g (D ∩ Iic c) ∧ GateUniform g (D ∩ Ici c) := by
  by_cases h : 0 ≤ g u
  · refine ⟨u,hu,Or.inl ?_,Or.inl ?_⟩
    all_goals intro x hx; exact h.trans (hg hu hx.1 (hD hx.1).1)
  by_cases h' : g v ≤ 0
  · refine ⟨u,hu,Or.inr ?_,Or.inr ?_⟩
    all_goals intro x hx; exact (hg hx.1 hv (hD hx.1).2).trans h'
  obtain ⟨c,hc,hcz⟩ := hzero (lt_of_not_ge h) (lt_of_not_ge h')
  refine ⟨c,hc,Or.inr ?_,Or.inl ?_⟩
  · intro x hx; rw [←hcz]; exact hg hx.1 hc hx.2
  · intro x hx; rw [←hcz]; exact hg hc hx.1 hx.2

/-- Since an affine scalar gate on a filled ordered affine line has only
one isolated zero, it admits a single original-parameter cut. -/
theorem affine_trace_gate_cut (τ : ℝ → ℝ) (D : Set ℝ) (u v a b : ℝ)
    (hD : D ⊆ Icc u v) (hu : u ∈ D) (hv : v ∈ D)
    (hm : MonotoneOn τ D) (hf : FillsBetween τ D) :
    ∃ c ∈ D, GateUniform (fun x => a+b*τ x) (D ∩ Iic c) ∧
      GateUniform (fun x => a+b*τ x) (D ∩ Ici c) := by
  have huv : u ≤ v := (hD hu).2
  have hpos : ∀ A B : ℝ, 0 ≤ B →
      ∃ c ∈ D, GateUniform (fun x => A+B*τ x) (D ∩ Iic c) ∧
        GateUniform (fun x => A+B*τ x) (D ∩ Ici c) := by
    intro A B hB
    apply monotone_gate_cut (fun x => A+B*τ x) hD hu hv
    · intro x hx y hy hxy
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hm hx hy hxy) hB) A
    · intro h1 h2
      have hBp : 0 < B := by
        by_contra! h'; have hBz : B = 0 := le_antisymm h' hB
        simp [hBz] at h1 h2; linarith
      have hroot : -A/B ∈ Icc (τ u) (τ v) := by
        exact ⟨(le_div_iff₀ hBp).2 (by linarith),(div_le_iff₀ hBp).2 (by linarith)⟩
      obtain ⟨c,hc,he⟩ := hf u hu v hv huv (-A/B) hroot
      exact ⟨c,hc.1,by rw [he]; field_simp [hBp.ne']; ring⟩
  by_cases h : 0 ≤ b
  · exact hpos a b h
  · obtain ⟨c,hc,h1,h2⟩ := hpos (-a) (-b) (by linarith)
    refine ⟨c,hc,?_,?_⟩
    · apply (gateUniform_neg _ _).mp
      convert h1 using 1 <;> funext x <;> ring
    · apply (gateUniform_neg _ _).mp
      convert h2 using 1 <;> funext x <;> ring

/-- Two gates require at most three intervals (zero-width pieces allowed).
Each gate has a fixed weak sign on each piece. -/
theorem two_gate_split {D : Set ℝ} {g h : ℝ → ℝ} {u v a b : ℝ}
    (hD : D ⊆ Icc u v) (ha : a ∈ D) (hb : b ∈ D)
    (ga : GateUniform g (D ∩ Iic a)) (ga' : GateUniform g (D ∩ Ici a))
    (hb0 : GateUniform h (D ∩ Iic b)) (hb1 : GateUniform h (D ∩ Ici b)) :
    ∃ c ∈ D, ∃ d ∈ D, u ≤ c ∧ c ≤ d ∧ d ≤ v ∧
      (GateUniform g (D ∩ Icc u c) ∧ GateUniform h (D ∩ Icc u c)) ∧
      (GateUniform g (D ∩ Icc c d) ∧ GateUniform h (D ∩ Icc c d)) ∧
      (GateUniform g (D ∩ Icc d v) ∧ GateUniform h (D ∩ Icc d v)) := by
  by_cases hab : a ≤ b
  · refine ⟨a,ha,b,hb,(hD ha).1,hab,(hD hb).2,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact ga.mono (fun _ hx => ⟨hx.1,hx.2.2⟩)
    · exact hb0.mono (fun _ hx => ⟨hx.1,hx.2.2.trans hab⟩)
    · exact ga'.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)
    · exact hb0.mono (fun _ hx => ⟨hx.1,hx.2.2⟩)
    · exact ga'.mono (fun _ hx => ⟨hx.1,hab.trans hx.2.1⟩)
    · exact hb1.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)
  · have hba : b ≤ a := le_of_not_ge hab
    refine ⟨b,hb,a,ha,(hD hb).1,hba,(hD ha).2,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact ga.mono (fun _ hx => ⟨hx.1,hx.2.2.trans hba⟩)
    · exact hb0.mono (fun _ hx => ⟨hx.1,hx.2.2⟩)
    · exact ga.mono (fun _ hx => ⟨hx.1,hx.2.2⟩)
    · exact hb1.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)
    · exact ga'.mono (fun _ hx => ⟨hx.1,hx.2.1⟩)
    · exact hb1.mono (fun _ hx => ⟨hx.1,hba.trans hx.2.1⟩)

/-- ReLU's restriction to a fixed weak-sign piece is a single affine map
of its scalar traversal coordinate, including zero signs. -/
theorem relu_affine_on_uniform {ι : Type*} (p v : ι → ℝ) (τ : ℝ → ℝ) (D : Set ℝ)
    (h : ∀ i, GateUniform (fun x => p i + τ x * v i) D) :
    ∃ q w : ι → ℝ, ∀ x ∈ D,
      (fun i => max (p i + τ x*v i) 0) = q + τ x • w := by
  classical
  let m : ι → Prop := fun i => ∀ x ∈ D, 0 ≤ p i + τ x*v i
  let q : ι → ℝ := fun i => if m i then p i else 0
  let w : ι → ℝ := fun i => if m i then v i else 0
  refine ⟨q,w,?_⟩
  intro x hx
  funext i
  by_cases hi : m i
  · simp [q,w,hi,max_eq_left (hi x hx)]
  · have hh := (h i).resolve_left hi
    simp [q,w,hi,max_eq_right (hh x hx)]



/-- Adding at most one input singleton per geometric exceptional point
works because the retained true states outside the deleted closed spans are
injective. In particular it covers arc endpoints, crossings and point labels. -/
theorem finite_exceptional_inputs {E : Type*} [DecidableEq E]
    (z : ℝ → E) (D : Set ℝ) (hi : InjOn z D) (P : Finset E) :
    ∃ S : Finset ℝ, S.card ≤ P.card ∧ ∀ x ∈ D, z x ∈ P → x ∈ S := by
  classical
  let f : E → ℝ := fun p => if h : ∃ x ∈ D, z x = p then Classical.choose h else 0
  refine ⟨P.image f,Finset.card_image_le,?_⟩
  intro x hx hp
  apply Finset.mem_image.mpr
  refine ⟨z x,hp,?_⟩
  have h' : ∃ t ∈ D, z t = z x := ⟨x,hx,rfl⟩
  change dite (∃ t ∈ D, z t = z x) (fun h => Classical.choose h) (fun _ => 0) = x
  rw [dif_pos h']
  exact hi (Classical.choose_spec h').1 hx (Classical.choose_spec h').2

/-- Gaps from previous layers remain deleted. This elementary composition
shows why the length budgets can be summed over layers without knowing the
number or length of the merged connected bad components. -/
theorem accumulate_bad_cover {I K D H B : Set ℝ}
    (h1 : I ⊆ K ∪ H) (h2 : K ⊆ D ∪ B) :
    I ⊆ D ∪ (H ∪ B) := by
  intro x hx
  rcases h1 hx with hx | hx
  · rcases h2 hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)
  · exact Or.inr (Or.inl hx)

theorem badSpans_append (A B : List (ℝ × ℝ)) :
    badSpans (A++B) = badSpans A ∪ badSpans B := by
  ext x
  simp only [badSpans,mem_setOf_eq,mem_union,List.mem_append]
  aesop

/-- Finite-layer accumulation of exact closed deletion lists. -/
theorem multiLayer_cover (I : Set ℝ) (K : ℕ → Set ℝ) (B : ℕ → List (ℝ × ℝ))
    (h0 : I ⊆ K 0) (hstep : ∀ j, K j ⊆ K (j+1) ∪ badSpans (B j)) :
    ∀ n : ℕ, I ⊆ K n ∪ ⋃ j < n, badSpans (B j) := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro x hx
    rcases ih hx with hx | hx
    · rcases hstep n hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (mem_iUnion₂.mpr ⟨n,Nat.lt_succ_self n,hx⟩)
    · obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp hx
      exact Or.inr (mem_iUnion₂.mpr ⟨j,Nat.lt_succ_of_lt hj,hx'⟩)

/-- Every primitive piece remains an affine segment under clipping. -/
theorem FillsBetween.clip {τ : ℝ → ℝ} {D : Set ℝ}
    (hf : FillsBetween τ D) {a b : ℝ} : FillsBetween τ (D ∩ Icc a b) := by
  intro l hl r hr hlr t ht
  obtain ⟨x,hx,he⟩ := hf l hl.1 r hr.1 hlr t ht
  exact ⟨x,⟨⟨hx.1,⟨hl.2.1.trans hx.2.1,hx.2.2.trans hr.2.2⟩⟩,hx.2⟩,he⟩

/-- Compact old affine edge, clipped at its gate-zero parameters: the
ReLU image is indeed an ordered primitive chunk, including degeneracies. -/
theorem make_relu_chunk
    (z g : ℝ → Fin 2 → ℝ) (τ : ℝ → ℝ) (D H : Set ℝ)
    (p v q w : Fin 2 → ℝ) (u v' : ℝ)
    (hD : IsCompact D) (hu : u ∈ D) (hv : v' ∈ D) (huv : u ≤ v')
    (hm : MonotoneOn τ D)
    (hz : ∀ x ∈ D, z x = p + τ x • v)
    (hg : ∀ x ∈ D, g x = q + τ x • w)
    (hi : InjOn z (D \ H))
    (hsign : ∀ i, GateUniform (fun x => q i + τ x*w i) (D ∩ Icc u v')) :
    ∃ C : OrderedChunk (fun x i => max (g x i) 0) H u v',
      C.domain = D ∩ Icc u v' := by
  let U := D ∩ Icc u v'
  obtain ⟨Q,W,hQW⟩ := relu_affine_on_uniform q w τ U hsign
  have hclip : ∀ x ∈ U, (fun i => max (g x i) 0) = Q+τ x • W := by
    intro x hx
    rw [hg x hx.1]
    exact hQW x hx
  have hiU : InjOn z (U \ H) := by
    apply hi.mono
    intro x hx
    exact ⟨hx.1.1,hx.2⟩
  have hmU : MonotoneOn τ U := by
    apply hm.mono
    exact inter_subset_left
  have Hgeo := affine_piece_of_injective z (fun x i => max (g x i) 0)
    U H τ p v Q W hmU
    (fun x hx => hz x hx.1) hclip hiU
  exact ⟨{
    domain := U
    compact := hD.inter_right isClosed_Icc
    ordered := fun _ h => h.2
    first := ⟨hu,le_rfl,huv⟩
    last := ⟨hv,huv,le_rfl⟩
    simple := Hgeo.1
    inj_or_constant := Hgeo.2
  },rfl⟩


/-- Finite-prefix form: no artificial extension of the input path is needed. -/
theorem erase_orderedChunks_fin {E : Type*} [TopologicalSpace E] [T2Space E]
    (z : ℝ → E) (H : Set ℝ) (hz : Continuous z)
    (u : ℕ → ℝ) (n : ℕ)
    (D : ∀ j : ℕ, j<n → OrderedChunk z H (u j) (u (j+1))) :
    ∃ S : TraceStack z H (u 0) (u n),
      S.spans.length = n ∧
        S.original = {x | x = u 0 ∨ ∃ j, ∃ hj : j<n, x ∈ (D j hj).domain} := by
  induction n with
  | zero => exact ⟨initialStack z H _,rfl,by ext x; simp [initialStack]⟩
  | succ n ih =>
    obtain ⟨S,hS,hO⟩ := ih (fun j hj => D j (Nat.lt_succ_of_lt hj))
    obtain ⟨c,d,T,hc,hd,hdom,hOr,hspan⟩ := S.push hz (D n (Nat.lt_succ_self n))
    refine ⟨T,by simp [hspan,hS],?_⟩
    rw [hOr,hO]
    ext x
    simp only [mem_union,mem_setOf_eq]
    constructor
    · rintro ((h | ⟨j,hj,hm⟩) | hm)
      · exact Or.inl h
      · exact Or.inr ⟨j,Nat.lt_succ_of_lt hj,hm⟩
      · exact Or.inr ⟨n,Nat.lt_succ_self _,hm⟩
    · rintro (h | ⟨j,hj,hm⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact Or.inl (Or.inr ⟨j,h,hm⟩)
        · exact Or.inr hm

/-- A coalesced straight run may consist of several primitive pieces separated
by previously identified gaps. Its scalar coordinate is still monotone and
fills every intermediate value. -/
theorem merge_affine_coordinates {K D : Set ℝ} {c d : ℝ} (τ : ℝ → ℝ)
    (hcd : c ≤ d) (hc : c ∈ K) (hd : d ∈ D)
    (hK : K ⊆ Iic c) (hD : D ⊆ Ici d)
    (hmK : MonotoneOn τ K) (hmD : MonotoneOn τ D)
    (hfK : FillsBetween τ K) (hfD : FillsBetween τ D)
    (he : τ c = τ d) : MonotoneOn τ (K ∪ D) ∧ FillsBetween τ (K ∪ D) := by
  have hcross : ∀ a ∈ K, ∀ b ∈ D, τ a ≤ τ b := by
    intro a ha b hb
    exact (hmK ha hc (hK ha)).trans (he.le.trans (hmD hd hb (hD hb)))
  have hrev : ∀ a ∈ D, ∀ b ∈ K, a ≤ b → a = b := by
    intro a ha b hb hab
    exact le_antisymm hab ((hK hb).trans (hcd.trans (hD ha)))
  constructor
  · intro a ha b hb hab
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact hmK ha hb hab
    · exact hcross a ha b hb
    · rw [hrev a ha b hb hab]
    · exact hmD ha hb hab
  · intro a ha b hb hab t ht
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · obtain ⟨x,hx,htx⟩ := hfK a ha b hb hab t ht
      exact ⟨x,⟨Or.inl hx.1,hx.2⟩,htx⟩
    · by_cases htc : t ≤ τ c
      · obtain ⟨x,hx,htx⟩ := hfK a ha c hc (hK ha) t ⟨ht.1,htc⟩
        exact ⟨x,⟨Or.inl hx.1,⟨hx.2.1,hx.2.2.trans (hcd.trans (hD hb))⟩⟩,htx⟩
      · have hdt : τ d ≤ t := he.ge.trans (le_of_not_ge htc)
        obtain ⟨x,hx,htx⟩ := hfD d hd b hb (hD hb) t ⟨hdt,ht.2⟩
        exact ⟨x,⟨Or.inr hx.1,⟨(hK ha).trans (hcd.trans hx.2.1),hx.2.2⟩⟩,htx⟩
    · have hab' := hrev a ha b hb hab
      have ht' : t = τ a := le_antisymm (by rw [hab']; exact ht.2) ht.1
      exact ⟨a,⟨Or.inr ha,le_rfl,hab⟩,ht'.symm⟩
    · obtain ⟨x,hx,htx⟩ := hfD a ha b hb hab t ht
      exact ⟨x,⟨Or.inr hx.1,hx.2⟩,htx⟩



/-- One old affine edge contributes at most three closed primitive chunks
with exact original-input domains. Equal endpoints and zero gates are
allowed, so no general-position assumption is introduced. -/
theorem split_relu_three_chunks
    (z g : ℝ → Fin 2 → ℝ) (τ : ℝ → ℝ) (D H : Set ℝ)
    (p v q w : Fin 2 → ℝ) (a b : ℝ)
    (hD : IsCompact D) (ho : D ⊆ Icc a b)
    (ha : a ∈ D) (hb : b ∈ D)
    (hm : MonotoneOn τ D) (hf : FillsBetween τ D)
    (hz : ∀ x ∈ D, z x = p + τ x • v)
    (hg : ∀ x ∈ D, g x = q + τ x • w)
    (hi : InjOn z (D \ H)) :
    ∃ c ∈ D, ∃ d ∈ D, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧
      ∃ (C₁ : OrderedChunk (fun x i => max (g x i) 0) H a c)
        (C₂ : OrderedChunk (fun x i => max (g x i) 0) H c d)
        (C₃ : OrderedChunk (fun x i => max (g x i) 0) H d b),
          C₁.domain = D ∩ Icc a c ∧ C₂.domain = D ∩ Icc c d ∧
          C₃.domain = D ∩ Icc d b ∧ C₁.domain ∪ C₂.domain ∪ C₃.domain = D := by
  let g₀ := fun x => q 0 + τ x*w 0
  let g₁ := fun x => q 1 + τ x*w 1
  obtain ⟨r,hr,h0,h0'⟩ : ∃ r ∈ D, GateUniform g₀ (D ∩ Iic r) ∧
      GateUniform g₀ (D ∩ Ici r) := by
    simpa only [g₀,mul_comm] using affine_trace_gate_cut τ D a b (q 0) (w 0) ho ha hb hm hf
  obtain ⟨s,hs,h1,h1'⟩ : ∃ s ∈ D, GateUniform g₁ (D ∩ Iic s) ∧
      GateUniform g₁ (D ∩ Ici s) := by
    simpa only [g₁,mul_comm] using affine_trace_gate_cut τ D a b (q 1) (w 1) ho ha hb hm hf
  obtain ⟨c,hc,d,hd,hac,hcd,hdb,hleft,hmiddle,hright⟩ :=
    two_gate_split ho hr hs h0 h0' h1 h1'
  have hall {S : Set ℝ} (h₀ : GateUniform g₀ S) (h₁ : GateUniform g₁ S) :
      ∀ i : Fin 2, GateUniform (fun x => q i+τ x*w i) S := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  obtain ⟨C₁,hC₁⟩ := make_relu_chunk z g τ D H p v q w a c hD ha hc hac hm hz hg hi
    (hall hleft.1 hleft.2)
  obtain ⟨C₂,hC₂⟩ := make_relu_chunk z g τ D H p v q w c d hD hc hd hcd hm hz hg hi
    (hall hmiddle.1 hmiddle.2)
  obtain ⟨C₃,hC₃⟩ := make_relu_chunk z g τ D H p v q w d b hD hd hb hdb hm hz hg hi
    (hall hright.1 hright.2)
  refine ⟨c,hc,d,hd,hac,hcd,hdb,C₁,C₂,C₃,hC₁,hC₂,hC₃,?_⟩
  rw [hC₁,hC₂,hC₃]
  ext x
  constructor
  · rintro ((hx|hx)|hx) <;> exact hx.1
  · intro hx
    have hxa := (ho hx).1
    have hxb := (ho hx).2
    by_cases hxc : x ≤ c
    · exact Or.inl (Or.inl ⟨hx,hxa,hxc⟩)
    by_cases hxd : x ≤ d
    · exact Or.inl (Or.inr ⟨hx,le_of_not_ge hxc,hxd⟩)
    · exact Or.inr ⟨hx,le_of_not_ge hxd,hxb⟩

/-- Relative order-convexity of the surviving parameters of one source
piece. Unlike convexity as a subset of ℝ, this permits prior-layer holes. -/
def SourceInterval (K P : Set ℝ) : Prop :=
  ∀ a ∈ K ∩ P, ∀ b ∈ K ∩ P, ∀ x ∈ P, a ≤ x → x ≤ b → x ∈ K

/-- Every previous source piece keeps an initial part of whatever it still
contributed; the fresh incoming piece cannot reinsert any strictly earlier
input. Endpoints shared with the fresh chunk can be treated separately. -/
theorem trim_old_source {K D P : Set ℝ} {c u d : ℝ}
    (hP : P ⊆ Iio u) (hD : D ⊆ Ici u) :
    trimTrace K D c d ∩ P = (K ∩ P) ∩ Iic c := by
  ext x
  constructor
  · intro hx
    rcases hx.1 with hx' | hx'
    · exact ⟨⟨hx'.1,hx.2⟩,hx'.2⟩
    · exact False.elim ((not_lt_of_ge (show u ≤ x from hD hx'.1)) (show x < u from hP hx.2))
  · intro hx
    exact ⟨Or.inl ⟨hx.1.1,hx.2⟩,hx.1.2⟩

theorem trim_new_source {K D P : Set ℝ} {c u d : ℝ}
    (hK : K ⊆ Iic u) (hP : P ⊆ D ∩ Ioi u) :
    trimTrace K D c d ∩ P = P ∩ Ici d := by
  ext x
  constructor
  · intro hx
    rcases hx.1 with hx' | hx'
    · exact False.elim ((not_lt_of_ge (show x ≤ u from hK hx'.1)) (show u < x from (hP hx.2).2))
    · exact ⟨hx.2,hx'.2⟩
  · intro hx
    exact ⟨Or.inr ⟨(hP hx.1).1,hx.2⟩,hx.1⟩

theorem sourceInterval_trim_old {K D P : Set ℝ} {c u d : ℝ}
    (hP : P ⊆ Iio u) (hD : D ⊆ Ici u) (h : SourceInterval K P) :
    SourceInterval (trimTrace K D c d) P := by
  intro a ha b hb x hx hax hxb
  rw [trim_old_source hP hD] at ha hb
  exact Or.inl ⟨h a ha.1 b hb.1 x hx hax hxb,hxb.trans hb.2⟩

theorem sourceInterval_trim_new {K D P : Set ℝ} {c u d : ℝ}
    (hK : K ⊆ Iic u) (hP : P ⊆ D ∩ Ioi u) :
    SourceInterval (trimTrace K D c d) P := by
  intro a ha b hb x hx hax hxb
  rw [trim_new_source hK hP] at ha hb
  exact Or.inr ⟨(hP hx).1,ha.2.trans hax⟩

/-- Given a source's retained core and an old-prefix crop, the portion of
that source can only be shortened at its terminal end. -/
theorem crop_source_slice {K P : Set ℝ} {r s c : ℝ}
    (h : K ∩ P = P ∩ Icc r s) :
    (K ∩ Iic c) ∩ P = P ∩ Icc r (min s c) := by
  ext x
  simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
  constructor
  · intro hx
    have hx' : x ∈ K ∩ P := ⟨hx.1.1,hx.2⟩
    rw [h] at hx'
    exact ⟨hx.2,hx'.2.1,hx'.2.2,hx.1.2⟩
  · intro hx
    have hx' : x ∈ P ∩ Icc r s := ⟨hx.1,hx.2.1,hx.2.2.1⟩
    rw [← h] at hx'
    exact ⟨⟨hx'.1,hx.2.2.2⟩,hx.1⟩



/-- Relative interval property of a source guarantees that its retained
coordinate image is an interval in ℝ; no missing values are introduced by
cropping its prefix and suffix even when input-domain gaps were present. -/
theorem source_coordinate_connected {K P : Set ℝ} (τ : ℝ → ℝ)
    (hK : SourceInterval K P) (hm : MonotoneOn τ P)
    (hf : FillsBetween τ P) : (τ '' (K ∩ P)).OrdConnected := by
  constructor
  intro a ha b hb t ht
  obtain ⟨a',ha',rfl⟩ := ha
  obtain ⟨b',hb',rfl⟩ := hb
  by_cases h : a' ≤ b'
  · obtain ⟨x,hx,he⟩ := hf a' ha'.2 b' hb'.2 h t ht
    exact ⟨x,⟨hK a' ha' b' hb' x hx.1 hx.2.1 hx.2.2,hx.1⟩,he⟩
  · have h' := hm hb'.2 ha'.2 (le_of_not_ge h)
    exact ⟨a',ha',le_antisymm ht.1 (ht.2.trans h')⟩

/-- In a finite collection of disjoint closed intervals, a nonempty
connected retained source belongs to a single interval. This formalizes
the reason one surviving source primitive cannot straddle two disjoint
maximal edges of the same supporting line. -/
theorem unique_closed_component {E ι : Type*} [TopologicalSpace E] [Finite ι]
    (S : Set E) (F : ι → Set E)
    (hs : IsPreconnected S) (hne : S.Nonempty)
    (hclosed : ∀ i, IsClosed (F i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hcover : S ⊆ ⋃ i, F i) : ∃! i, S ⊆ F i := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
  refine ⟨i,?_,?_⟩
  · let V := ⋃ j : {j : ι // j ≠ i}, F j
    have hV : IsClosed V := isClosed_iUnion_of_finite (fun j => hclosed j)
    have hVdisj : Disjoint (F i) V := by
      refine disjoint_left.mpr ?_
      intro y hy hyV
      obtain ⟨j,hj⟩ := mem_iUnion.mp hyV
      exact (disjoint_left.mp (hdisj i j (Ne.symm j.2))) hy hj
    have hcov : S ⊆ F i ∪ V := by
      intro y hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover hy)
      by_cases he : j=i
      · exact Or.inl (he ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
    have he : S ∩ (F i ∩ V) = ∅ := by rw [disjoint_iff_inter_eq_empty.mp hVdisj, inter_empty]
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hs) _ _ (hclosed i) hV hcov he
      with H | H
    · exact H
    · exact False.elim ((disjoint_left.mp hVdisj) hi (H hx))
  · intro j hj
    by_contra h
    exact (disjoint_left.mp (hdisj i j (Ne.symm h))) hi (hj hx)


end CWL
#print axioms CWL.leastLatestHit
#print axioms CWL.trim_noReturn
#print axioms CWL.trim_good_injective

#print axioms CWL.TraceStack.push
#print axioms CWL.erase_orderedChunks
#print axioms CWL.total_span_length

#print axioms CWL.affine_piece_of_injective
#print axioms CWL.two_gate_split
#print axioms CWL.relu_affine_on_uniform

#print axioms CWL.finite_exceptional_inputs
#print axioms CWL.multiLayer_cover
#print axioms CWL.make_relu_chunk

#print axioms CWL.erase_orderedChunks_fin
#print axioms CWL.merge_affine_coordinates

#print axioms CWL.split_relu_three_chunks
#print axioms CWL.sourceInterval_trim_old
#print axioms CWL.sourceInterval_trim_new
#print axioms CWL.crop_source_slice

#print axioms CWL.source_coordinate_connected
#print axioms CWL.unique_closed_component
