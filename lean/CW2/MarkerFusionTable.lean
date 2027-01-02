import CW2.MarkerFusionCore
import CW2.Table

noncomputable section
namespace CW2.Table
open Dyadic

/-- Encoded block grids, in coarse-to-fine order. -/
def RefinesGrid (p q : CellPass) : Prop :=
  ∃ d : ℕ, 0 < d ∧ q.blocks=d*p.blocks ∧ p.scale=(d:ℝ)*q.scale

private theorem level_params (h : ℝ) (r m j : ℕ) (rows : ℕ→ℕ→ℝ) {p : CellPass}
    (hp : p∈level h r m rows j) : p.blocks=m ∧ p.scale=(2:ℝ)^r := by
  induction j with
  | zero => simp [level] at hp
  | succ j ih =>
    simp only [level,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hh|rfl|rfl
    · exact ih hh
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩

private theorem level_pairwise (h : ℝ) (r m j : ℕ) (rows : ℕ→ℕ→ℝ) :
    (level h r m rows j).Pairwise RefinesGrid := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  obtain ⟨h₁,h₂⟩ := level_params h r m _ rows (List.getElem_mem hi)
  obtain ⟨h₃,h₄⟩ := level_params h r m _ rows (List.getElem_mem hj)
  refine ⟨1,by decide,?_,?_⟩ <;> simp [h₁,h₂,h₃,h₄]

private theorem raw_params (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) {p : CellPass}
    (hp : p∈raw h R r rows) :
    ∃ k ≤ R, p.blocks=2^(R-k) ∧ p.scale=(2:ℝ)^(r+k) := by
  induction R generalizing r rows with
  | zero =>
    have ⟨h₁,h₂⟩ := level_params h r 1 (nbits r) rows (p:=p) (by simpa only [raw] using hp)
    exact ⟨0,by omega,by simpa using h₁,by simpa using h₂⟩
  | succ R ih =>
    rw [raw,List.mem_append] at hp
    rcases hp with hh|hh
    · obtain ⟨k,hk,hb,hs⟩ := ih (r+1) _ hh
      exact ⟨k+1,by omega,by simpa [show R+1-(k+1)=R-k by omega] using hb,
        by simpa [Nat.add_assoc,Nat.add_comm 1 k] using hs⟩
    · have ⟨h₁,h₂⟩ := level_params h r (2^(R+1)) (nbits r) rows hh
      exact ⟨0,by omega,by simpa using h₁,by simpa using h₂⟩

theorem raw_pairwise (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) :
    (raw h R r rows).Pairwise RefinesGrid := by
  induction R generalizing r rows with
  | zero => exact level_pairwise h r 1 (nbits r) rows
  | succ R ih =>
    rw [raw,List.pairwise_append]
    refine ⟨ih (r+1) _, level_pairwise h r (2^(R+1)) (nbits r) rows,?_⟩
    intro p hp q hq
    obtain ⟨k,hk,hb,hs⟩ := raw_params h R (r+1) _ hp
    obtain ⟨h₁,h₂⟩ := level_params h r (2^(R+1)) (nbits r) rows hq
    refine ⟨2^(k+1),by positivity,?_,?_⟩
    · rw [hb,h₁,← pow_add]
      congr 1; omega
    · rw [hs,h₂,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
      congr 1; omega

private theorem index_params {l : List CellPass} {n : ℕ} {p : CellPass}
    (hp : p∈indexFrom n l) :
    ∃ q∈l, p.blocks=q.blocks ∧ p.scale=q.scale := by
  induction l generalizing n with
  | nil => simp [indexFrom] at hp
  | cons q l ih =>
    change p∈{q with start:=n}::indexFrom (n+q.blocks) l at hp
    rcases List.mem_cons.mp hp with he|hh
    · subst p; exact ⟨q,List.mem_cons_self,rfl,rfl⟩
    · obtain ⟨v,hv,e,f⟩ := ih hh
      exact ⟨v,List.mem_cons_of_mem _ hv,e,f⟩

theorem index_pairwise (n : ℕ) (l : List CellPass) (h : l.Pairwise RefinesGrid) :
    (indexFrom n l).Pairwise RefinesGrid := by
  induction l generalizing n with
  | nil => simp [indexFrom]
  | cons p ps ih =>
    rw [indexFrom,List.pairwise_cons]
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
    refine ⟨?_,ih (n+p.blocks) h₂⟩
    intro q hq
    obtain ⟨v,hv,hb,hs⟩ := index_params hq
    obtain ⟨d,hd,hb',hs'⟩ := h₁ _ hv
    exact ⟨d,hd,hb.trans hb',by simpa only [hs] using hs'⟩

theorem build_pairwise (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) :
    (build h R r rows).Pairwise RefinesGrid :=
  index_pairwise 0 _ (raw_pairwise h R r rows)

theorem spec_markers_nested (γ : ℝ) {l : List CellPass} (hl : l.Pairwise RefinesGrid)
    (spec : CellPass→ScanSpec)
    (hb : ∀ p, (spec p).blocks=p.blocks) (ha : ∀ p, (spec p).scale=p.scale) :
    (l.map spec).Pairwise (Fusion.PassNested γ) := by
  rw [List.pairwise_map]
  apply hl.imp
  intro p q hh
  obtain ⟨d,hd,hb',ha'⟩ := hh
  exact Fusion.pass_refines γ d hd (by simpa only [hb] using hb') (by simpa only [ha] using ha')

end CW2.Table
