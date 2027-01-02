import CW2.TableBudget
import CW2.MarkerFusionTable

noncomputable section
namespace CW2.GroupTable
open Dyadic

/-- Both bit families have equal amplitude. Reflection exchanges the centers;
the minus sign below compensates the orientation of the reflected branch. -/
def pass (h : ℝ) (r m j : ℕ) (rows : ℕ→ℕ→ℝ) (right : Bool) : CellPass :=
  let p := Table.pass h r m j rows right
  let q := Table.pass h r m j rows (!right)
  {p with bits := fun i k => if k%2=0 then p.bits i k else !(q.bits i k)}

def level (h : ℝ) (r m : ℕ) (rows : ℕ→ℕ→ℝ) : ℕ → List CellPass
  | 0 => []
  | j+1 => level h r m rows j ++ [pass h r m j rows false,pass h r m j rows true]

def raw (h : ℝ) : ℕ → ℕ → (ℕ→ℕ→ℝ) → List CellPass
  | 0,r,rows => level h r 1 rows (nbits r)
  | R+1,r,rows => raw h R (r+1) (fun i => coarsen (rows i)) ++
      level h r (2^(R+1)) rows (nbits r)

def deal {α : Type*} (g i : ℕ) (ps : List α) : List α :=
  ((ps.zipIdx i).filter fun p => p.2%7=g).map Prod.fst

def groupRaw (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) (g : ℕ) : List CellPass :=
  (deal g 0 (raw h R r rows).reverse).reverse

def group (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) (g : ℕ) :=
  Table.indexFrom 0 (groupRaw h R r rows g)

def weight (p : CellPass) : ℕ × ℕ := (p.blocks,p.blocks.log2)

theorem deal_cons {α : Type*} (g i : ℕ) (p : α) (ps : List α) :
    deal g i (p::ps) = if i%7=g then p::deal g (i+1) ps else deal g (i+1) ps := by
  by_cases h : i%7=g <;> simp [deal,h]

theorem deal_sublist {α : Type*} (g i : ℕ) (ps : List α) :
    (deal g i ps).Sublist ps := by
  induction ps generalizing i with
  | nil => simp [deal]
  | cons p ps ih =>
    rw [deal_cons]
    split
    · exact (ih (i+1)).cons₂ _
    · exact (ih (i+1)).cons _

theorem groupRaw_sublist (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) (g : ℕ) :
    (groupRaw h R r rows g).Sublist (raw h R r rows) := by
  simpa only [groupRaw,List.reverse_reverse] using
    (deal_sublist g 0 (raw h R r rows).reverse).reverse

theorem deal_map {α β : Type*} (f : α→β) (g i : ℕ) (ps : List α) :
    (deal g i ps).map f=deal g i (ps.map f) := by
  induction ps generalizing i with
  | nil => simp [deal]
  | cons p ps ih =>
    simp only [List.map_cons,deal_cons]
    by_cases e : i%7=g <;> simp [e,ih]

/-- Any per-pass observable unaffected by rewriting the two digit functions
has exactly the original list of observations. -/
theorem raw_project {α : Type*} (f : CellPass→α)
    (hf : ∀ p b, f {p with bits:=b}=f p)
    (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) :
    (raw h R r rows).map f = (Table.raw h R r rows).map f := by
  have hl : ∀ r m (rows : ℕ→ℕ→ℝ) b,
      (level h r m rows b).map f=(Table.level h r m rows b).map f := by
    intro r m rows b
    induction b with
    | zero => rfl
    | succ b ih => simp only [level,Table.level,List.map_append,List.map_cons,List.map_nil,ih,pass,hf]
  induction R generalizing r rows with
  | zero => exact hl r 1 rows _
  | succ R ih => simp only [raw,Table.raw,List.map_append,ih,hl]

theorem index_project {α : Type*} (f : CellPass→α) (hf : ∀ p n, f {p with start:=n}=f p)
    (n : ℕ) (ps : List CellPass) : (Table.indexFrom n ps).map f=ps.map f := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih => simp only [Table.indexFrom,List.map_cons,hf,ih]

theorem sum_deal {α M : Type*} [AddCommMonoid M] (f : α→M) (i : ℕ) (ps : List α) :
    ∑ g ∈ Finset.range 7, ((deal g i ps).map f).sum=(ps.map f).sum := by
  induction ps generalizing i with
  | nil => simp [deal]
  | cons p ps ih =>
    have he (g : ℕ) : ((deal g i (p::ps)).map f).sum =
        (if i%7=g then f p else 0)+((deal g (i+1) ps).map f).sum := by
      rw [deal_cons]; split_ifs <;> simp
    simp_rw [he]
    rw [Finset.sum_add_distrib,ih]
    simp [Finset.sum_ite_eq, Nat.mod_lt i (show 0 <7 by decide)]

theorem group_sum {M : Type*} [AddCommMonoid M] (f : CellPass→M)
    (hf : ∀ p n, f {p with start:=n}=f p)
    (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) :
    ∑ g ∈ Finset.range 7, ((group h R r rows g).map f).sum=((raw h R r rows).map f).sum := by
  simp only [group,index_project f hf,groupRaw,List.map_reverse,List.sum_reverse]
  simpa only [List.map_reverse,List.sum_reverse] using sum_deal f 0 (raw h R r rows).reverse

/- Grid data transported from the original table, instead of assuming new
geometric hypotheses for the seven restricted scans. -/
private def geometryKey (p : CellPass) : ℕ × ℝ × ℝ := (p.blocks,p.scale,p.offset)

theorem group_geometry (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) (g : ℕ) {p : CellPass}
    (hp : p∈group h R r rows g) :
    0 < p.blocks ∧ 1 ≤ p.scale ∧ 3*p.scale/2 ≤ p.offset ∧ p.offset ≤ 5*p.scale/2 ∧
      (p.blocks:ℝ)*p.scale=(2:ℝ)^(R+r) := by
  obtain ⟨v,hv,e,_⟩ := Table.index_mem hp
  have hv' := (groupRaw_sublist h R r rows g).subset hv
  have ht : geometryKey v ∈ (Table.raw h R r rows).map geometryKey := by
    rw [←raw_project geometryKey (fun _ _ => rfl)]
    exact List.mem_map_of_mem hv'
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp ht
  have hb := congrArg Prod.fst eq
  have hs := congrArg (fun k : ℕ×ℝ×ℝ => k.2.1) eq
  have ho := congrArg (fun k : ℕ×ℝ×ℝ => k.2.2) eq
  dsimp [geometryKey] at hb hs ho
  rw [e]
  simpa only [←hb,←hs,←ho] using Table.geometry h R r rows hq

theorem group_pairwise (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) (g : ℕ) :
    (group h R r rows g).Pairwise Table.RefinesGrid := by
  apply Table.index_pairwise
  apply List.Pairwise.sublist (groupRaw_sublist h R r rows g)
  let rel := fun a b : ℕ×ℝ => ∃ d : ℕ, 0 < d ∧ b.1=d*a.1 ∧ a.2=(d:ℝ)*b.2
  let key := fun p : CellPass => (p.blocks,p.scale)
  have ht : ((Table.raw h R r rows).map key).Pairwise rel := by
    rw [List.pairwise_map]
    exact Table.raw_pairwise h R r rows
  rw [←raw_project key (fun _ _ => rfl),List.pairwise_map] at ht
  exact ht

theorem group_power (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) (g : ℕ) {p : CellPass}
    (hp : p∈group h R r rows g) : ∃ k ≤ R, p.blocks=2^k := by
  have lvl : ∀ r m (rows : ℕ→ℕ→ℝ) j, ∀ q∈level h r m rows j, q.blocks=m := by
    intro r m rows j
    induction j with
    | zero => simp [level]
    | succ j ih =>
      intro q hq
      simp only [level,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with hv|rfl|rfl
      · exact ih _ hv
      · rfl
      · rfl
  have recP : ∀ R r (rows : ℕ→ℕ→ℝ), ∀ q∈raw h R r rows, ∃ k ≤ R,q.blocks=2^k := by
    intro R
    induction R with
    | zero =>
      intro r rows q hq; exact ⟨0,le_rfl,by simpa using lvl r 1 rows (nbits r) q hq⟩
    | succ R ih =>
      intro r rows q hq
      rw [raw,List.mem_append] at hq
      rcases hq with hv|hv
      · obtain ⟨k,hk,e⟩ := ih _ _ q hv
        exact ⟨k,by omega,e⟩
      · exact ⟨R+1,le_rfl,lvl _ _ _ _ q hv⟩
  obtain ⟨v,hv,e,_⟩ := Table.index_mem hp
  rw [e]
  exact recP R r rows v ((groupRaw_sublist h R r rows g).subset hv)

end CW2.GroupTable
