import CW2.Table

noncomputable section
namespace CW2.Table
open Dyadic

theorem level_length (h : ℝ) (r m j : ℕ) (rows : ℕ→ℕ→ℝ) :
    (level h r m rows j).length=2*j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [level,ih]; omega

theorem level_blocks (h : ℝ) (r m j : ℕ) (rows : ℕ→ℕ→ℝ) {p : CellPass}
    (hp : p∈level h r m rows j) : p.blocks=m := by
  induction j with
  | zero => simp [level] at hp
  | succ j ih =>
    simp only [level,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hh|rfl|rfl
    · exact ih hh
    · rfl
    · rfl

theorem index_mem {n : ℕ} {l : List CellPass} {p : CellPass} (hp : p ∈ indexFrom n l) :
    ∃ q∈l, (p = {q with start := p.start}) ∧ p.start + p.blocks ≤ n+mass l := by
  induction l generalizing n with
  | nil => simp [indexFrom] at hp
  | cons q l ih =>
    change p∈{q with start:=n}::indexFrom (n+q.blocks) l at hp
    rcases List.mem_cons.mp hp with he | hh
    · subst p
      exact ⟨q,List.mem_cons_self,rfl,by simp only [mass_cons]; omega⟩
    · obtain ⟨v,hv,e,hb⟩ := ih hh
      exact ⟨v,List.mem_cons_of_mem _ hv,e,by simp only [mass_cons]; omega⟩

@[simp] theorem length_index (n : ℕ) (l : List CellPass) : (indexFrom n l).length=l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons p l ih => simp [indexFrom,ih]

def ledger (s : ℕ) (l : List CellPass) := (l.map (fun p => p.cost s)).sum
@[simp] theorem ledger_append (s : ℕ) (l t : List CellPass) :
    ledger s (l++t)=ledger s l+ledger s t := by simp [ledger,List.sum_append]

theorem sum_cap {l : List CellPass} {s C : ℕ} (hc : ∀ p∈l, p.cost s≤C) :
    ledger s l ≤ l.length*C := by
  induction l with
  | nil => simp [ledger]
  | cons p l ih =>
    have hh := Nat.add_le_add (hc p List.mem_cons_self) (ih (fun q hq => hc _ (List.mem_cons_of_mem _ hq)))
    simpa [ledger,Nat.add_mul,Nat.add_comm] using hh

theorem level_cost (h : ℝ) (r m j s n : ℕ) (rows : ℕ→ℕ→ℝ) :
    ledger s (indexFrom n (level h r m rows j)) =
      (2*j)*(4*(s+1+n)+10*m)+2*m*(2*j)*(2*j+1) := by
  induction j with
  | zero => simp [level,ledger,indexFrom]
  | succ j ih =>
    rw [level,indexFrom_append,ledger_append,ih,level_mass]
    simp [indexFrom,ledger,pass,CellPass.cost,CellPass.wordLength]
    ring

theorem scan_bound (h : ℝ) (R r s : ℕ) (rows : ℕ→ℕ→ℝ) :
    ledger s (build h R r rows) ≤ Depth.scan s r R := by
  induction R generalizing r rows with
  | zero =>
    rw [build,raw,level_cost]
    simp [Depth.scan,Depth.planes,nbits]
  | succ R ih =>
    let rows' := fun i => coarsen (rows i)
    have h₁ := ih (r+1) rows'
    have h₂ := level_cost h r (2^(R+1)) (nbits r) s (Depth.prefixSize (r+1) R) rows
    have hb : 2*nbits r = Depth.planes r := by rfl
    rw [hb] at h₂
    unfold build
    rw [raw,indexFrom_append,ledger_append,mass_raw,Nat.zero_add,h₂,Depth.scan]
    have h₁' : ledger s (indexFrom 0 (raw h R (r+1) (fun i => coarsen (rows i)))) ≤ Depth.scan s (r+1) R := h₁
    omega

private theorem level_geometry (h : ℝ) (R r j : ℕ) (rows : ℕ→ℕ→ℝ) {p : CellPass}
    (hp : p∈level h r (2^R) rows j) : 0<p.blocks ∧ 1≤p.scale ∧
      3*p.scale/2≤p.offset ∧ p.offset≤5*p.scale/2 ∧
      (p.blocks:ℝ)*p.scale = (2:ℝ)^(R+r) := by
  induction j with
  | zero => simp [level] at hp
  | succ j ih =>
    simp only [level,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hh|he|he
    · exact ih hh
    all_goals
      subst p
      simp only [pass,Bool.false_eq_true,if_false,if_true,Nat.cast_pow,Nat.cast_ofNat]
      refine ⟨by positivity,by exact one_le_pow₀ (by norm_num),by nlinarith [show 0<(2:ℝ)^r by positivity],by nlinarith [show 0<(2:ℝ)^r by positivity],?_⟩
      exact (pow_add (2:ℝ) R r).symm

/-- Geometry of every emitted pass, including the last one-block level. -/
theorem geometry (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) {p : CellPass}
    (hp : p∈raw h R r rows) : 0<p.blocks ∧ 1≤p.scale ∧
      3*p.scale/2≤p.offset ∧ p.offset≤5*p.scale/2 ∧
      (p.blocks:ℝ)*p.scale = (2:ℝ)^(R+r) := by
  induction R generalizing r rows with
  | zero => exact level_geometry h 0 r (nbits r) rows hp
  | succ R ih =>
    rw [raw,List.mem_append] at hp
    rcases hp with hh | hh
    · simpa [show R+(r+1)=R+1+r by omega] using ih (r+1) _ hh
    · exact level_geometry h (R+1) r (nbits r) rows hh

theorem build_geometry (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) {p : CellPass}
    (hp : p∈build h R r rows) : 0<p.blocks ∧ 1≤p.scale ∧
      3*p.scale/2≤p.offset ∧ p.offset≤5*p.scale/2 ∧
      (p.blocks:ℝ)*p.scale = (2:ℝ)^(R+r) := by
  obtain ⟨q,hq,e,_⟩ := index_mem hp
  rw [e]
  exact geometry h R r rows (p:=q) hq
end CW2.Table
