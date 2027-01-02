import CWL.HistoryRelations

noncomputable section
open CW4 MvPolynomial
namespace CWL.Geometry
variable {σ : Type*} {m n : ℕ}

/-- Symbolic old maximal edge, with endpoint/corner seed IDs and
a persistent old carrier label. -/
structure SeedEdge (m : ℕ) where
  carrier : Fin m
  a : SeedID m
  b : SeedID m
  origin : ℕ

def cutSeed (i : Fin m) (j : Fin 2) : SeedID m := .inr (.inr (i,j))
def seedEvent {n} (s : SeedID m) (mask : Fin 2 → Bool) : HistPointID m n :=
    .inr (.inl (.inl (s,mask)))

section Stage
variable (old : Fin m → PWire σ) (rows : Fin 2 → PRow σ) (ends : Fin 2 → HomPoint σ)
variable (u : σ → ℝ)

def seedValue (p : SeedID m) : V 2 := (seedAt old rows ends p).value u

def seedValid (p : SeedID m) : Prop := eval u (seedAt old rows ends p).den ≠ 0

def seedOn (e : SeedEdge m) (p : SeedID m) : Prop :=
  ∃ s : ℝ, lineAt u (old e.carrier) s = seedValue old rows ends u p

def endpointGate (p : SeedID m) (j : Fin 2) : ℝ :=
  (rows j).apply u (seedValue old rows ends u p)

/-- Strictly opposite endpoint signs require exactly one interior cut.
A zero at the endpoint is already a vertex, so is not inserted again. -/
def strictCross (e : SeedEdge m) (j : Fin 2) : Prop :=
  (endpointGate old rows ends u e.a j < 0 ∧ 0 < endpointGate old rows ends u e.b j) ∨
  (0 < endpointGate old rows ends u e.a j ∧ endpointGate old rows ends u e.b j < 0)

/-- Compare cut positions in actual traversal order without evaluating a
recursively composed quotient: use either nonconstant coordinate. -/
def cutOrder (e : SeedEdge m) : Prop :=
  let A := seedValue old rows ends u e.a
  let B := seedValue old rows ends u e.b
  let P := seedValue old rows ends u (cutSeed e.carrier 0)
  let Q := seedValue old rows ends u (cutSeed e.carrier 1)
  if A 0 < B 0 then P 0 ≤ Q 0 else
  if B 0 < A 0 then Q 0 ≤ P 0 else
  if A 1 < B 1 then P 1 ≤ Q 1 else Q 1 ≤ P 1

def seedPath (e : SeedEdge m) : List (SeedID m) := by
  classical
  exact
    if strictCross old rows ends u e 0 then
      if strictCross old rows ends u e 1 then
        if cutOrder old rows ends u e then
          [e.a,cutSeed e.carrier 0,cutSeed e.carrier 1,e.b]
        else [e.a,cutSeed e.carrier 1,cutSeed e.carrier 0,e.b]
      else [e.a,cutSeed e.carrier 0,e.b]
    else if strictCross old rows ends u e 1 then
      [e.a,cutSeed e.carrier 1,e.b]
    else [e.a,e.b]

def seedMask (p q : SeedID m) (j : Fin 2) : Bool := by
  classical exact decide (0 < endpointGate old rows ends u p j ∨
                           0 < endpointGate old rows ends u q j)

def seedCarrier (c : Fin m) (mask : Fin 2 → Bool) : Fin (m+2) :=
  if mask 0 && mask 1 then ⟨c.val,by omega⟩
  else if mask 0 then ⟨m,by omega⟩ else ⟨m+1,by omega⟩

end Stage

section Semantics
variable {old : Fin m → PWire σ} {rows : Fin 2 → PRow σ}
variable {ends : Fin 2 → HomPoint σ} {u : σ→ℝ}

theorem strictCross_cut_valid (e : SeedEdge m) (j : Fin 2)
    (h : strictCross old rows ends u e j)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b) :
    seedValid old rows ends u (cutSeed e.carrier j) := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  change (endpointGate _ _ _ _ e.a j < 0 ∧ 0 < endpointGate _ _ _ _ e.b j) ∨ _ at h
  unfold endpointGate at h
  rw [← hs, ← ht, gate_on_line, gate_on_line] at h
  change eval u (cutDen (rows j) (old e.carrier)) ≠ 0
  intro hz
  simp only [hz,mul_zero,add_zero] at h
  rcases h with h|h <;> linarith [h.1,h.2]

theorem seedPath_valid (e : SeedEdge m)
    (ha : seedValid old rows ends u e.a) (hb : seedValid old rows ends u e.b)
    (hon : seedOn old rows ends u e e.a) (hon' : seedOn old rows ends u e e.b) :
    ∀ p ∈ seedPath old rows ends u e, seedValid old rows ends u p := by
  classical
  intro p hp
  unfold seedPath at hp
  split at hp
  · rename_i h₀
    have hc₀ := strictCross_cut_valid e 0 h₀ hon hon'
    split at hp
    · rename_i h₁
      have hc₁ := strictCross_cut_valid e 1 h₁ hon hon'
      split at hp <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false] <;> rcases hp with h|h|h|h <;> subst p <;> assumption
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h <;> subst p <;> assumption
  · split at hp
    · rename_i h₁
      have hc₁ := strictCross_cut_valid e 1 h₁ hon hon'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h <;> subst p <;> assumption
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h <;> subst p <;> assumption

theorem seedPath_length (e : SeedEdge m) :
    (seedPath old rows ends u e).length ≤ 4 := by
  classical
  unfold seedPath
  split <;> (try split) <;> (try split) <;> simp

end Semantics

section Compare
variable {old : Fin m → PWire σ} {new : Fin n → PWire σ}
variable {rows : Fin 2 → PRow σ} {ends : Fin 2 → HomPoint σ}
variable {u v : σ → ℝ}
variable (H : ∀ q : StageQuery m n, Agree (eval u (stagePoly old new rows ends q))
    (eval v (stagePoly old new rows ends q)))

include H in
theorem seedValid_same (s : SeedID m) : seedValid old rows ends u s ↔ seedValid old rows ends v s :=
  stage_valid H (.inl s)

include H in
theorem seedValue_order (p q : SeedID m) (a : Fin 2)
    (hp : seedValid old rows ends u p) (hq : seedValid old rows ends u q) :
    (seedValue old rows ends u p a < seedValue old rows ends u q a ↔
     seedValue old rows ends v p a < seedValue old rows ends v q a) ∧
    (seedValue old rows ends u p a = seedValue old rows ends u q a ↔
     seedValue old rows ends v p a = seedValue old rows ends v q a) :=
  stage_order H (.inl p) (.inl q) a hp hq

include H in
theorem endpointGate_same (p : SeedID m) (j : Fin 2)
    (hp : seedValid old rows ends u p) :
    Agree (endpointGate old rows ends u p j) (endpointGate old rows ends v p j) :=
  stage_gate_sign H (.inl p) j hp

theorem Agree.pos {x y : ℝ} (h : Agree x y) : 0 < x ↔ 0 < y := by
  simpa only [not_le] using not_congr h.2

include H in
theorem strictCross_same (e : SeedEdge m) (j : Fin 2)
    (ha : seedValid old rows ends u e.a) (hb : seedValid old rows ends u e.b) :
    strictCross old rows ends u e j ↔ strictCross old rows ends v e j := by
  unfold strictCross
  rw [(endpointGate_same H e.a j ha).lt_zero,
      (endpointGate_same H e.b j hb).lt_zero,
      (endpointGate_same H e.a j ha).pos,
      (endpointGate_same H e.b j hb).pos]

include H in
theorem cutOrder_same (e : SeedEdge m)
    (ha : seedValid old rows ends u e.a) (hb : seedValid old rows ends u e.b)
    (hc : ∀ j, seedValid old rows ends u (cutSeed e.carrier j)) :
    cutOrder old rows ends u e ↔ cutOrder old rows ends v e := by
  classical
  unfold cutOrder
  dsimp only
  have leq (x y : SeedID m) (k : Fin 2)
      (hx : seedValid old rows ends u x) (hy : seedValid old rows ends u y) :
      seedValue old rows ends u x k ≤ seedValue old rows ends u y k ↔
      seedValue old rows ends v x k ≤ seedValue old rows ends v y k := by
    simpa only [not_lt] using not_congr (seedValue_order H y x k hy hx).1
  simp only [(seedValue_order H e.a e.b 0 ha hb).1,
    (seedValue_order H e.b e.a 0 hb ha).1,
    (seedValue_order H e.a e.b 1 ha hb).1,
    leq (cutSeed e.carrier 0) (cutSeed e.carrier 1) 0 (hc 0) (hc 1),
    leq (cutSeed e.carrier 1) (cutSeed e.carrier 0) 0 (hc 1) (hc 0),
    leq (cutSeed e.carrier 0) (cutSeed e.carrier 1) 1 (hc 0) (hc 1),
    leq (cutSeed e.carrier 1) (cutSeed e.carrier 0) 1 (hc 1) (hc 0)]

include H in
theorem seedPath_same (e : SeedEdge m)
    (ha : seedValid old rows ends u e.a) (hb : seedValid old rows ends u e.b)
    (hon : seedOn old rows ends u e e.a) (hon' : seedOn old rows ends u e e.b) :
    seedPath old rows ends u e = seedPath old rows ends v e := by
  classical
  have h₀ := strictCross_same H e 0 ha hb
  have h₁ := strictCross_same H e 1 ha hb
  by_cases h0 : strictCross old rows ends u e 0
  · have h0' := h₀.mp h0
    by_cases h1 : strictCross old rows ends u e 1
    · have h1' := h₁.mp h1
      have hc (j : Fin 2) : seedValid old rows ends u (cutSeed e.carrier j) :=
        strictCross_cut_valid e j (by fin_cases j <;> assumption) hon hon'
      have he := cutOrder_same H e ha hb hc
      by_cases hOrd : cutOrder old rows ends u e
      · have hOrd' := he.mp hOrd
        simp only [seedPath,if_pos h0,if_pos h0',if_pos h1,if_pos h1',if_pos hOrd,if_pos hOrd']
      · have hOrd' := fun h => hOrd (he.mpr h)
        simp only [seedPath,if_pos h0,if_pos h0',if_pos h1,if_pos h1',if_neg hOrd,if_neg hOrd']
    · have h1' := fun h => h1 (h₁.mpr h)
      simp only [seedPath,if_pos h0,if_pos h0',if_neg h1,if_neg h1']
  · have h0' := fun h => h0 (h₀.mpr h)
    by_cases h1 : strictCross old rows ends u e 1
    · have h1' := h₁.mp h1
      simp only [seedPath,if_neg h0,if_neg h0',if_pos h1,if_pos h1']
    · have h1' := fun h => h1 (h₁.mpr h)
      simp only [seedPath,if_neg h0,if_neg h0',if_neg h1,if_neg h1']

include H in
theorem seedMask_same (p q : SeedID m) (j : Fin 2)
    (hp : seedValid old rows ends u p) (hq : seedValid old rows ends u q) :
    seedMask old rows ends u p q j = seedMask old rows ends v p q j := by
  classical
  unfold seedMask
  simp only [(endpointGate_same H p j hp).pos, (endpointGate_same H q j hq).pos]

def seedTrit (old : Fin m → PWire σ) (rows : Fin 2 → PRow σ) (ends : Fin 2 → HomPoint σ) (u : σ→ℝ) (p q : SeedID m) (j : Fin 2) : ℕ := by
  classical exact if 0 < endpointGate old rows ends u p j ∨ 0 < endpointGate old rows ends u q j then 2
  else if endpointGate old rows ends u p j < 0 ∨ endpointGate old rows ends u q j < 0 then 0 else 1

include H in
theorem seedTrit_same (p q : SeedID m) (j : Fin 2)
    (hp : seedValid old rows ends u p) (hq : seedValid old rows ends u q) :
    seedTrit old rows ends u p q j = seedTrit old rows ends v p q j := by
  classical
  unfold seedTrit
  simp only [(endpointGate_same H p j hp).pos,(endpointGate_same H q j hq).pos,
    (endpointGate_same H p j hp).lt_zero,(endpointGate_same H q j hq).lt_zero]

end Compare

def seedPairs {α : Type*} : List α → List (α × α)
  | p::q::ps => (p,q)::seedPairs (q::ps)
  | _ => []

theorem seedPairs_length {α : Type*} (ps : List α) :
    (seedPairs ps).length = ps.length - 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q ps =>
      simp only [seedPairs,List.length_cons] at ih ⊢
      omega

theorem seedPairs_mem {α : Type*} {p q : α} {ps : List α}
    (h : (p,q) ∈ seedPairs ps) : p ∈ ps ∧ q ∈ ps := by
  induction ps with
  | nil => simp [seedPairs] at h
  | cons a ps ih =>
    cases ps with
    | nil => simp [seedPairs] at h
    | cons b ps =>
      simp only [seedPairs,List.mem_cons,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|h
      · simp
      · have hh := ih h
        exact ⟨List.mem_cons_of_mem _ hh.1,List.mem_cons_of_mem _ hh.2⟩

/-- The discrete incoming image certificate, independent of a chosen
geometric stack decoder. Fields deliberately use the exact Tag IDs. -/
structure IncomingSeedTag (m : ℕ) where
  carrier : Fin (m+2)
  a : HistPointID m (m+2)
  b : HistPointID m (m+2)
  origin : ℕ

section Generate
variable (old : Fin m→PWire σ) (rows : Fin 2→PRow σ) (ends : Fin 2→HomPoint σ)
variable (u : σ→ℝ)

def makeSeedTag (e : SeedEdge m) (pq : SeedID m × SeedID m) : IncomingSeedTag m :=
  let M := seedMask old rows ends u pq.1 pq.2
  ⟨seedCarrier e.carrier M,seedEvent pq.1 M,seedEvent pq.2 M,
    9*e.origin+3*seedTrit old rows ends u pq.1 pq.2 0+seedTrit old rows ends u pq.1 pq.2 1⟩

def incomingSeedTags (e : SeedEdge m) : List (IncomingSeedTag m) :=
  (seedPairs (seedPath old rows ends u e)).map (makeSeedTag old rows ends u e)

theorem incomingSeedTags_length (e : SeedEdge m) :
    (incomingSeedTags old rows ends u e).length ≤ 3 := by
  rw [incomingSeedTags,List.length_map,seedPairs_length]
  have := seedPath_length (old:=old) (rows:=rows) (ends:=ends) (u:=u) e
  omega

end Generate

section Matching
variable {old : Fin m→PWire σ} {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}
variable {new : Fin (m+2)→PWire σ} {u v : σ→ℝ}
variable (H : ∀ q : StageQuery m (m+2), Agree (eval u (stagePoly old new rows ends q))
    (eval v (stagePoly old new rows ends q)))

include H in
theorem incomingSeedTags_same (e : SeedEdge m)
    (ha : seedValid old rows ends u e.a) (hb : seedValid old rows ends u e.b)
    (hon : seedOn old rows ends u e e.a) (hon' : seedOn old rows ends u e e.b) :
    incomingSeedTags old rows ends u e = incomingSeedTags old rows ends v e := by
  unfold incomingSeedTags
  rw [← seedPath_same H e ha hb hon hon']
  apply List.map_congr_left
  intro pq hpq
  obtain ⟨hp,hq⟩ := seedPairs_mem hpq
  have hp' := seedPath_valid e ha hb hon hon' pq.1 hp
  have hq' := seedPath_valid e ha hb hon hon' pq.2 hq
  have hm : seedMask old rows ends u pq.1 pq.2 = seedMask old rows ends v pq.1 pq.2 := by
    funext j; exact seedMask_same H pq.1 pq.2 j hp' hq'
  simp only [makeSeedTag,hm,
      seedTrit_same H pq.1 pq.2 0 hp' hq',seedTrit_same H pq.1 pq.2 1 hp' hq']

end Matching

#print axioms incomingSeedTags_same
#print axioms incomingSeedTags_length
end CWL.Geometry
