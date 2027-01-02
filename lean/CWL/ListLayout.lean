import CWL.TurnGroups

/-! Model-independent lookup tables for concrete retained cells and the
canonical seed edges of the next stage. Both tables are deterministic
functions of the shared stage signature and the common input program. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n : ℕ}

def runEnd (W : Fin n→PWire σ) (u : σ→ℝ) (t : ℕ→TaggedEdge m n) (i : ℕ) : ℕ→ℕ
  | 0 => i
  | r+1 => by classical exact if turnAt W u t i then i else runEnd W u t (i+1) r

theorem runEnd_spec (W : Fin n→PWire σ) (u : σ→ℝ) (t : ℕ→TaggedEdge m n) (i r : ℕ) :
    let e := runEnd W u t i r
    i ≤ e ∧ e ≤ i+r ∧ (e=i+r ∨ turnAt W u t e) ∧ runHead W u t e=runHead W u t i := by
  induction r generalizing i with
  | zero => exact ⟨le_rfl,le_rfl,Or.inl rfl,rfl⟩
  | succ r ih =>
    dsimp only; rw [runEnd]; split
    · rename_i h; exact ⟨le_rfl,by omega,Or.inr h,rfl⟩
    · rename_i h
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (i+1)
      refine ⟨by omega,by omega,?_,h₄.trans (by rw [runHead,if_neg h])⟩
      rcases h₃ with q|q
      · exact Or.inl (by omega)
      · exact Or.inr q

structure NextSeed (n : ℕ) where
  carrier : Fin n
  first : CornerID n
  last : CornerID n
  origin : ℕ

def seedOfRun (W : Fin n→PWire σ) (w : σ→ℝ) (t : ℕ→TaggedEdge m n) (k e : ℕ) : NextSeed n :=
  let h := runHead W w t e
  ⟨(t h).carrier,leftCorner t h,rightCorner t k e,h⟩

def listGroup (W : Fin n→PWire σ) (w : σ→ℝ) (st : List (TaggedEdge m n)) (i : ℕ) : ℕ :=
  match st with
  | [] => 0
  | e::rs => runHead W w (fun j => (e::rs).getD j e) i

def terminalIndices (W : Fin n→PWire σ) (w : σ→ℝ) (t : ℕ→TaggedEdge m n) (k : ℕ) : List ℕ := by
  classical exact (List.range (k+1)).filter (fun i => decide (i=k ∨ turnAt W w t i))

theorem terminalIndices_spec (W : Fin n→PWire σ) (w : σ→ℝ) (t : ℕ→TaggedEdge m n) (k i) :
    i ∈ terminalIndices W w t k ↔ i ≤ k ∧ (i=k ∨ turnAt W w t i) := by
  simp [terminalIndices,Nat.lt_succ_iff]

def seedLayout (W : Fin n→PWire σ) (w : σ→ℝ) : List (TaggedEdge m n) → List (NextSeed n)
  | [] => []
  | e::rs =>
    let t := fun j => (e::rs).getD j e
    (terminalIndices W w t rs.length).map (seedOfRun W w t rs.length)

/-- Every primitive belongs to one of the maximal seed edges listed for
the actual cropped chain. -/
theorem covered_by_layout (W : Fin n→PWire σ) (u : σ→ℝ) (e : TaggedEdge m n)
    (rs : List (TaggedEdge m n)) (i : ℕ) (hi : i ≤ rs.length) :
    let st := e::rs
    ∃ S ∈ seedLayout W u st, S.origin=listGroup W u st i := by
  let t := fun j => (e::rs).getD j e
  let k := rs.length
  let q := runEnd W u t i (k-i)
  have eq : i+(k-i)=k := by dsimp [k]; omega
  obtain ⟨_,h₁,h₂,h₃⟩ := runEnd_spec W u t i (k-i)
  have hm : q ∈ terminalIndices W u t k :=
    (terminalIndices_spec W u t k q).2 ⟨by rwa [←eq],by rwa [←eq]⟩
  exact ⟨_,List.mem_map.mpr ⟨q,hm,rfl⟩,h₃⟩

/-- The maximal edge containing a retained raw source. This lookup is
undefined when the originating edge/mask cell was fully popped. -/
def sourceLayout (W : Fin n→PWire σ) (u : σ→ℝ) (st : List (TaggedEdge m n)) :=
  tagOwner st (listGroup W u st)

theorem same_layout {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {u v : σ→ℝ}
    (h : ∀ q : StageQuery m n, Agree (eval u (stagePoly old new rows ends q))
      (eval v (stagePoly old new rows ends q))) (st : List (TaggedEdge m n)) :
    seedLayout new u st=seedLayout new v st ∧ sourceLayout new u st=sourceLayout new v st := by
  cases st with
  | nil => exact ⟨rfl,rfl⟩
  | cons e rs =>
    let t := fun j => (e::rs).getD j e
    have hH := same_run_heads h t
    have ht (i : ℕ) : turnAt new u t i ↔ turnAt new v t i :=
      not_congr (stage_parallel h (.inr (t i).carrier) (.inr (t (i+1)).carrier))
    have hT : terminalIndices new u t rs.length=terminalIndices new v t rs.length := by
      unfold terminalIndices
      apply List.filter_congr; intro i hi
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,ht i]
    have hs (i : ℕ) : seedOfRun new u t rs.length i=seedOfRun new v t rs.length i := by
      simp only [seedOfRun,hH]
    refine ⟨?_,?_⟩
    · change (terminalIndices new u t rs.length).map _ = (terminalIndices new v t rs.length).map _
      rw [hT]; exact congrArg (fun f => List.map f _) (funext hs)
    · have g : listGroup new u (e::rs)=listGroup new v (e::rs) := funext hH
      exact congrArg (tagOwner (e::rs)) g

/-- A whole stage has a single shared next-layer layout and shared
source-to-edge transport table, not a separate choice per sample. -/
theorem real_stage_tables {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {u v : σ→ℝ}
    (h : ∀ q : StageQuery m n, Agree (eval u (stagePoly old new rows ends q))
      (eval v (stagePoly old new rows ends q))) (input : List (TaggedEdge m n))
    (hu : ∀ e ∈ input, Ready (HistAt old new rows ends) new u e)
    (hv : ∀ e ∈ input, Ready (HistAt old new rows ends) new v e) :
    let Su := input.foldl (snapPush old new rows ends u) []
    let Sv := input.foldl (snapPush old new rows ends v) []
    seedLayout new u Su = seedLayout new v Sv ∧ sourceLayout new u Su = sourceLayout new v Sv := by
  dsimp only
  rw [same_stage_replay input h hu hv [] (by simp) (by simp)]
  exact same_layout h _

#print axioms covered_by_layout
#print axioms real_stage_tables
end CWL.Geometry
