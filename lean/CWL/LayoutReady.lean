import CWL.ListLayout
import CWL.StackLinks

/-! Every emitted maximal seed edge has valid, correctly incident endpoints,
as a consequence of the actual tag stack traversal. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial Set
variable {σ : Type*} {m n : ℕ}
variable {P : SiteMap σ m n} {u : σ→ℝ}

theorem links_last {e : TaggedEdge m n} {s : List (TaggedEdge m n)} {x y : V 2}
    (h : Links P u x y (e::s)) (defE : TaggedEdge m n) :
    vertex P u ((e::s).getD s.length defE).b = y := by
  induction s generalizing e x with
  | nil => exact h.2
  | cons f s ih =>
    simpa only [List.length_cons,List.getD_cons_succ] using ih h.2

theorem links_next {e : TaggedEdge m n} {s : List (TaggedEdge m n)} {x y : V 2}
    (h : Links P u x y (e::s)) (defE : TaggedEdge m n) :
    ∀ i < s.length, vertex P u ((e::s).getD i defE).b =
      vertex P u ((e::s).getD (i+1) defE).a := by
  induction s generalizing e x with
  | nil => intro i hi; simp at hi
  | cons f s ih =>
    intro i hi
    cases i with
    | zero => exact h.2.1
    | succ i =>
      simpa only [List.getD_cons_succ] using ih h.2 i (by simpa using hi)

theorem getD_mem {α : Type*} {l : List α} {i : ℕ} (h : i<l.length) (d : α) :
    l.getD i d ∈ l := by
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some] using
    List.getElem_mem h

def SeedReady (W : Fin n→PWire σ) (rows : Fin 2→PRow σ) (ep : Fin 2→HomPoint σ)
    (u : σ→ℝ) (s : NextSeed n) : Prop :=
  ∀ p ∈ [s.first,s.last], let z := seedAt W rows ep (asSeed p)
    eval u z.den ≠ 0 ∧ z.value u ∈ range ((W s.carrier).evaluate u).atParam

theorem seedLayout_ready {W : Fin n→PWire σ} {ep : Fin 2→HomPoint σ}
    (rows : Fin 2→PRow σ) (st : List (TaggedEdge m n))
    (ok : ∀ e ∈ st, Ready P W u e)
    (nz : ∀ e ∈ st, Positive P u e)
    (links : Links P u ((ep 0).value u) ((ep 1).value u) st)
    (ends : ∀ j : Fin 2, eval u (ep j).den ≠ 0) :
    ∀ s ∈ seedLayout W u st, SeedReady W rows ep u s := by
  cases st with
  | nil => simp [seedLayout]
  | cons e tail =>
    let t := fun j => (e::tail).getD j e
    have mem (j : ℕ) (hj : j ≤ tail.length) : t j ∈ e::tail :=
      getD_mem (by simp only [List.length_cons]; omega) e
    have first : (ep 0).value u = (P (t 0).a).value u := links.1
    have last : (ep 1).value u = (P (t tail.length).b).value u := (links_last links e).symm
    intro S hS
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hS
    obtain ⟨hk,stp⟩ := (terminalIndices_spec W u t tail.length i).1 hi
    have hh := run_seed_correct (rows:=rows) (fun j hj => ok _ (mem j hj)) (fun j hj => nz _ (mem j hj))
      (links_next links e) ⟨ends 0,first⟩ ⟨ends 1,last⟩ hk stp
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact ⟨hh.1.1,hh.1.2.2⟩
    · exact ⟨hh.2.1,hh.2.2.2⟩

/-- Full finite fold readiness, without assumptions on any intermediate stack. -/
theorem replay_ready {old : Fin m→PWire σ} {new : Fin n→PWire σ} {rows : Fin 2→PRow σ}
    {ends : Fin 2→HomPoint σ} {w : σ→ℝ} (input s : List (TaggedEdge m n))
    (hi : ∀ e∈input, Ready (HistAt old new rows ends) new w e)
    (hs : ∀ e∈s, Ready (HistAt old new rows ends) new w e) :
    ∀ e∈input.foldl (snapPush old new rows ends w) s, Ready (HistAt old new rows ends) new w e := by
  induction input generalizing s with
  | nil => exact hs
  | cons a input ih =>
    exact ih _ (fun e he => hi _ (List.mem_cons_of_mem _ he)) (snapPush_ready _ _ hs (hi _ (by simp)))

/-- In particular the next layer may start from the actual reduced seed
layout. These endpoints are in the original polynomial list. -/
theorem full_stage_seed_ready {old : Fin m→PWire σ} {new : Fin n→PWire σ} {rows : Fin 2→PRow σ}
    {ends : Fin 2→HomPoint σ} {eps : Fin 2→HomPoint σ} {w : σ→ℝ}
    (nextRows : Fin 2→PRow σ) (input : List (TaggedEdge m n))
    (hi : ∀ e∈input, Ready (HistAt old new rows ends) new w e)
    (links : Links (HistAt old new rows ends) w ((eps 0).value w) ((eps 1).value w) input)
    (he : ∀ j : Fin 2, eval w (eps j).den ≠ 0) :
    ∀ S ∈ seedLayout new w (input.foldl (snapPush old new rows ends w) []),
      SeedReady new nextRows eps w S := by
  apply seedLayout_ready nextRows _ (replay_ready _ _ hi (by simp)) (replay_positive _ _ (by simp))
    (replay_links [] input (x:=(eps 0).value w) (mid:=(eps 0).value w) (by rfl) links) he

#print axioms full_stage_seed_ready
end CWL.Geometry
