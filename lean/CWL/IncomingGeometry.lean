import CWL.CutGeometry

noncomputable section
open CW4 MvPolynomial
namespace CWL.Geometry
variable {σ : Type*} {m : ℕ}
variable {old : Fin m → PWire σ} {rows : Fin 2 → PRow σ}
variable {ends : Fin 2 → HomPoint σ} {u : σ→ℝ}

def seedCoord (old : Fin m→PWire σ) (rows : Fin 2→PRow σ)
    (ends : Fin 2→HomPoint σ) (u : σ→ℝ) (e : SeedEdge m) : Fin 2 :=
  if seedValue old rows ends u e.a 0 = seedValue old rows ends u e.b 0 then 1 else 0

def pointTime (old : Fin m→PWire σ) (rows : Fin 2→PRow σ)
    (ends : Fin 2→HomPoint σ) (u : σ→ℝ) (e : SeedEdge m) (x : V 2) :=
  let j := seedCoord old rows ends u e
  (x j - seedValue old rows ends u e.a j) /
    (seedValue old rows ends u e.b j - seedValue old rows ends u e.a j)

def seedTime (old : Fin m→PWire σ) (rows : Fin 2→PRow σ)
    (ends : Fin 2→HomPoint σ) (u : σ→ℝ) (e : SeedEdge m) (p : SeedID m) :=
  pointTime old rows ends u e (seedValue old rows ends u p)

theorem seedCoord_nonzero (e : SeedEdge m) (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b) :
    seedValue old rows ends u e.b (seedCoord old rows ends u e) -
      seedValue old rows ends u e.a (seedCoord old rows ends u e) ≠ 0 := by
  unfold seedCoord
  split
  · rename_i h
    rw [sub_ne_zero]; intro h1
    apply hne; funext j; fin_cases j
    · exact h
    · exact h1.symm
  · rename_i h; exact sub_ne_zero.mpr (fun he => h he.symm)

theorem pointTime_edgeAt (e : SeedEdge m)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b) (r : ℝ) :
    pointTime old rows ends u e (edgeAt old rows ends u e r) = r := by
  simp only [pointTime,edgeAt,interp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply (div_eq_iff (seedCoord_nonzero e hne)).mpr
  ring

theorem seedTime_a (e : SeedEdge m) : seedTime old rows ends u e e.a=0 := by simp [seedTime,pointTime]

theorem seedTime_b (e : SeedEdge m)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b) :
    seedTime old rows ends u e e.b=1 := div_self (seedCoord_nonzero e hne)

theorem seedTime_cut (e : SeedEdge m) (j : Fin 2)
    (h : strictCross old rows ends u e j)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b) :
    seedTime old rows ends u e (cutSeed e.carrier j) = rootTime old rows ends u e j := by
  rw [seedTime,cutSeed_point e j h ha hb,pointTime_edgeAt e hne]

theorem seedPath_cut_mem (e : SeedEdge m) (j : Fin 2) (h : strictCross old rows ends u e j) :
    cutSeed e.carrier j ∈ seedPath old rows ends u e := by
  classical
  fin_cases j
  · change strictCross old rows ends u e 0 at h
    change cutSeed e.carrier 0 ∈ _
    unfold seedPath; rw [if_pos h]; split <;> (try split) <;> simp
  · change strictCross old rows ends u e 1 at h
    change cutSeed e.carrier 1 ∈ _
    unfold seedPath; by_cases h0 : strictCross old rows ends u e 0
    · rw [if_pos h0,if_pos h]; split <;> simp
    · rw [if_neg h0,if_pos h]; simp

theorem seedPath_sorted (e : SeedEdge m)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b) :
    (seedPath old rows ends u e).Pairwise
      (fun p q => seedTime old rows ends u e p ≤ seedTime old rows ends u e q) := by
  classical
  let r := rootTime old rows ends u e 0
  let s := rootTime old rows ends u e 1
  have hA := seedTime_a (old:=old) (rows:=rows) (ends:=ends) (u:=u) e
  have hB := seedTime_b e hne
  by_cases h0 : strictCross old rows ends u e 0
  · have r0 := (crossing_time e 0 h0).1
    have r1 := (crossing_time e 0 h0).2.1
    have ht0 := seedTime_cut e 0 h0 ha hb hne
    unfold seedPath
    rw [if_pos h0]
    by_cases h1 : strictCross old rows ends u e 1
    · have s0 := (crossing_time e 1 h1).1
      have s1 := (crossing_time e 1 h1).2.1
      have ht1 := seedTime_cut e 1 h1 ha hb hne
      rw [if_pos h1]
      by_cases hc : cutOrder old rows ends u e
      · have hh := (cutOrder_iff_time e h0 h1 ha hb hne).mp hc
        rw [if_pos hc]
        simp [hA,hB,ht0,ht1,r0.le,r1.le,s0.le,s1.le,hh]
      · have hh := le_of_lt (lt_of_not_ge (fun h => hc ((cutOrder_iff_time e h0 h1 ha hb hne).mpr h)))
        rw [if_neg hc]
        simp [hA,hB,ht0,ht1,r0.le,r1.le,s0.le,s1.le,hh]
    · rw [if_neg h1]
      simp [hA,hB,ht0,r0.le,r1.le]
  · unfold seedPath
    rw [if_neg h0]
    by_cases h1 : strictCross old rows ends u e 1
    · have s0 := (crossing_time e 1 h1).1
      have s1 := (crossing_time e 1 h1).2.1
      rw [if_pos h1]
      simp [hA,hB,seedTime_cut e 1 h1 ha hb hne,s0.le,s1.le]
    · rw [if_neg h1]
      simp [hA,hB]

theorem seedPath_points (e : SeedEdge m)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b) :
    ∀ p ∈ seedPath old rows ends u e,
      seedTime old rows ends u e p ∈ Set.Icc (0:ℝ) 1 ∧
        seedValue old rows ends u p = edgeAt old rows ends u e (seedTime old rows ends u e p) := by
  classical
  let good := fun p =>
    seedTime old rows ends u e p ∈ Set.Icc (0:ℝ) 1 ∧
    seedValue old rows ends u p = edgeAt old rows ends u e (seedTime old rows ends u e p)
  have hA : good e.a := by
    dsimp only [good]; rw [seedTime_a]; simp [edgeAt,interp]
  have hB : good e.b := by
    dsimp only [good]; rw [seedTime_b e hne]; simp [edgeAt,interp]
  have hcut (j : Fin 2) (h : strictCross old rows ends u e j) :
      good (cutSeed e.carrier j) := by
    dsimp only [good]; rw [seedTime_cut e j h ha hb hne]
    exact ⟨⟨(crossing_time e j h).1.le,(crossing_time e j h).2.1.le⟩,cutSeed_point e j h ha hb⟩
  intro p hp
  change good p
  unfold seedPath at hp
  split at hp
  · rename_i h0
    have hc0 := hcut 0 h0
    split at hp
    · rename_i h1
      have hc1 := hcut 1 h1
      split at hp <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hp <;>
        rcases hp with h|h|h|h <;> subst p <;> assumption
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h <;> subst p <;> assumption
  · split at hp
    · rename_i h1
      have hc1 := hcut 1 h1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h <;> subst p <;> assumption
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h <;> subst p <;> assumption

theorem pair_order {A : Type*} {t : A→ℝ} {xs : List A} {a b : A}
    (hs : xs.Pairwise (fun a b=> t a≤t b)) (h : (a,b) ∈ seedPairs xs) : t a≤t b := by
  induction xs with
  | nil => simp [seedPairs] at h
  | cons x xs ih =>
    cases xs with
    | nil => simp [seedPairs] at h
    | cons y ys =>
      simp only [seedPairs,List.mem_cons,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|h
      · exact (List.pairwise_cons.mp hs).1 _ (by simp)
      · exact ih (List.pairwise_cons.mp hs).2 h

theorem adjacent_no_between {A : Type*} (t : A→ℝ) {xs : List A} {a b c : A}
    (hs : xs.Pairwise (fun a b=> t a≤t b)) (h : (a,b) ∈ seedPairs xs) (hc : c∈xs) :
    ¬ (t a < t c ∧ t c < t b) := by
  induction xs with
  | nil => simp at hc
  | cons x xs ih =>
    cases xs with
    | nil => simp [seedPairs] at h
    | cons y ys =>
      simp only [seedPairs,List.mem_cons,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|h
      · rcases List.mem_cons.mp hc with rfl|hc
        · simp
        · intro hcontr
          rcases List.mem_cons.mp hc with h'|h'
          · subst c; linarith only [hcontr.2]
          · have hl := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c h'
            linarith only [hcontr.2,hl]
      · rcases List.mem_cons.mp hc with rfl|hc
        · have ha := (seedPairs_mem h).1
          have hl := (List.pairwise_cons.mp hs).1 a ha
          intro hcontr; linarith only [hcontr.1,hl]
        · exact ih (List.pairwise_cons.mp hs).2 h hc

#print axioms seedPath_sorted
#print axioms seedPath_points
end CWL.Geometry
