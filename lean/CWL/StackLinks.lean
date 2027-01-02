import CWL.TaggedReplay

/-! The actual label stack stays connected in chronological order, with the
original endpoints, after cropping, loops, and suppression of zero pieces.
The empty stack is permitted precisely for a point connection. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n : ℕ}
abbrev vertex (P : SiteMap σ m n) (w : σ→ℝ) (j : HistPointID m n) := (P j).value w

def Links (P : SiteMap σ m n) (w : σ→ℝ) (x y : V 2) : List (TaggedEdge m n) → Prop
  | [] => x=y
  | e::s => x=vertex P w e.a ∧ Links P w (vertex P w e.b) y s

theorem links_append {P : SiteMap σ m n} {w} {x y : V 2}
    (s t : List (TaggedEdge m n)) :
    Links P w x y (s++t) ↔ ∃ mid : V 2, Links P w x mid s ∧ Links P w mid y t := by
  induction s generalizing x with
  | nil => simp [Links]
  | cons e s ih =>
    simp only [List.cons_append,Links,ih]
    constructor
    · rintro ⟨h,mid,h₁,h₂⟩; exact ⟨mid,⟨h,h₁⟩,h₂⟩
    · rintro ⟨mid,⟨h,h₁⟩,h₂⟩; exact ⟨h,mid,h₁,h₂⟩

theorem links_take {P : SiteMap σ m n} {w} {x y : V 2}
    {s : List (TaggedEdge m n)} (H : Links P w x y s) (i : Fin s.length) :
    Links P w x (vertex P w (s.get i).a) (s.take i.val) := by
  induction s generalizing x with
  | nil => exact Fin.elim0 i
  | cons e s ih =>
    cases i using Fin.cases with
    | zero => exact H.1
    | succ j =>
      exact ⟨H.1,ih H.2 j⟩

theorem keep_links (P : SiteMap σ m n) (w) (e : TaggedEdge m n) :
    Links P w (vertex P w e.a) (vertex P w e.b) (keepPositive P w e) := by
  classical unfold keepPositive; split
  · assumption
  · exact ⟨rfl,rfl⟩

theorem snapPush_links {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {w : σ→ℝ}
    (s : List (TaggedEdge m n)) (e : TaggedEdge m n) {x : V 2}
    (H : Links (HistAt old new rows ends) w x (vertex (HistAt old new rows ends) w e.a) s) :
    Links (HistAt old new rows ends) w x (vertex (HistAt old new rows ends) w e.b)
      (snapPush old new rows ends w s e) := by
  classical
  dsimp only [snapPush]; split
  · exact (links_append ..).2 ⟨_,H,keep_links ..⟩
  · rename_i i c _
    apply (links_append ..).2
    let p := HistAt old new rows ends
    let q := winnerSite s.get e c
    refine ⟨vertex p w q,?_,keep_links p w { e with a:=q }⟩
    exact (links_append ..).2 ⟨vertex p w (s.get i).a,links_take H i,keep_links p w { (s.get i) with b:=q }⟩

theorem replay_links {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {w : σ→ℝ}
    (s input : List (TaggedEdge m n)) {x mid y : V 2}
    (oldLinks : Links (HistAt old new rows ends) w x mid s)
    (newLinks : Links (HistAt old new rows ends) w mid y input) :
    Links (HistAt old new rows ends) w x y (input.foldl (snapPush old new rows ends w) s) := by
  induction input generalizing mid s with
  | nil => change mid=y at newLinks; subst mid; exact oldLinks
  | cons e tail ih =>
    dsimp only [Links] at newLinks
    rw [newLinks.1] at oldLinks
    exact ih _ (snapPush_links s e oldLinks) newLinks.2

theorem links_nonempty {P : SiteMap σ m n} {w : σ→ℝ} {x y : V 2}
    {s : List (TaggedEdge m n)} (h : Links P w x y s) (ne : x≠y) : s≠[] := by
  rintro rfl; exact ne h

def Positive (P : SiteMap σ m n) (w : σ→ℝ) (e : TaggedEdge m n) :=
  vertex P w e.a ≠ vertex P w e.b

theorem keep_positive {P : SiteMap σ m n} {w} {q : TaggedEdge m n} :
    ∀ e ∈ keepPositive P w q, Positive P w e := by
  classical
  unfold keepPositive; split
  · simp
  · rename_i h; intro e he; simp only [List.mem_singleton] at he; subst e; exact h

theorem snapPush_positive {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {w : σ→ℝ}
    {s : List (TaggedEdge m n)} (h : ∀ e ∈ s, Positive (HistAt old new rows ends) w e)
    (z : TaggedEdge m n) :
    ∀ e ∈ snapPush old new rows ends w s z, Positive (HistAt old new rows ends) w e := by
  intro e he; dsimp only [snapPush] at he; split at he
  · rcases List.mem_append.mp he with hs|hk
    · exact h _ hs
    · exact keep_positive _ hk
  · rcases List.mem_append.mp he with prev|hk
    · rcases List.mem_append.mp prev with pre|cut
      · exact h _ (List.mem_of_mem_take pre)
      · exact keep_positive _ cut
    · exact keep_positive _ hk

theorem replay_positive {old : Fin m→PWire σ} {new : Fin n→PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ} {w : σ→ℝ}
    (input s : List (TaggedEdge m n)) (h : ∀ e ∈ s, Positive (HistAt old new rows ends) w e) :
    ∀ e ∈ input.foldl (snapPush old new rows ends w) s, Positive (HistAt old new rows ends) w e := by
  induction input generalizing s with
  | nil => exact h
  | cons z input ih => exact ih _ (snapPush_positive h z)

#print axioms replay_links
#print axioms replay_positive
end CWL.Geometry
