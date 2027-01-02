import Mathlib

/-! Fixed-slope networks, scalar targets, and the planar input. -/
noncomputable section
namespace CW4
open Set

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Aff (i o : ℕ) := V i →ᵃ[ℝ] V o

def rho (α x : ℝ) := max x (α*x)
def act (α : ℝ) {n : ℕ} (x : V n) : V n := fun j => rho α (x j)
def vec1 (x : ℝ) : V 1 := fun _ => x
def vec2 (x y : ℝ) : V 2 := ![x, y]

inductive Net (α : ℝ) : ℕ → ℕ → Type
  | out {i o : ℕ} (A : Aff i o) : Net α i o
  | layer {i h o : ℕ} (A : Aff i h) (tail : Net α h o) : Net α i o

namespace Net
def eval {α i o} : Net α i o → V i → V o
  | .out A, x => A x
  | .layer A t, x => t.eval (act α (A x))

def widths {α i o} : Net α i o → List ℕ
  | .out _ => []
  | @Net.layer _ _ h _ _ t => h :: t.widths

def depth {α i o} (n : Net α i o) : ℕ := n.widths.length

def pre {α i j o} (B : Aff i j) : Net α j o → Net α i o
  | .out A => .out (A.comp B)
  | .layer A t => .layer (A.comp B) t

def thenNet {α i j o} : Net α i j → Net α j o → Net α i o
  | .out A, q => q.pre A
  | .layer A t, q => .layer A (t.thenNet q)

@[simp] theorem eval_pre {α i j o} (n : Net α j o) (B : Aff i j) (x : V i) :
    (n.pre B).eval x = n.eval (B x) := by cases n <;> rfl

@[simp] theorem widths_pre {α i j o} (n : Net α j o) (B : Aff i j) :
    (n.pre B).widths = n.widths := by cases n <;> rfl

@[simp] theorem eval_thenNet {α i j o} (n : Net α i j) (q : Net α j o) (x : V i) :
    (n.thenNet q).eval x = q.eval (n.eval x) := by
  induction n with
  | out A => simp [thenNet, eval]
  | layer A t ih => simp [thenNet, eval, ih]

@[simp] theorem widths_thenNet {α i j o} (n : Net α i j) (q : Net α j o) :
    (n.thenNet q).widths = n.widths ++ q.widths := by
  induction n with
  | out A => simp [thenNet, widths]
  | layer A t ih => simp [thenNet, widths, ih]

@[simp] theorem depth_thenNet {α i j o} (n : Net α i j) (q : Net α j o) :
    (n.thenNet q).depth = n.depth + q.depth := by simp [depth]
end Net

def ExactWidth {α i o} (w : ℕ) (n : Net α i o) : Prop := ∀ d ∈ n.widths, d = w
def BoundWidth {α i o} (w : ℕ) (n : Net α i o) : Prop := ∀ d ∈ n.widths, d ≤ w

def ApproxOn {i o : ℕ} (α : ℝ) (w D : ℕ) (K : Set (V i)) (F : V i → V o) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : Net α i o, ExactWidth w n ∧ n.depth ≤ D ∧
    ∀ x ∈ K, ∀ j, |n.eval x j - F x j| < ε

def seg : Set ℝ := Icc 0 1

/-- The first and second continuous one-sided derivatives at endpoints are
included. The data are witnesses, not extra bounds on any target class. -/
def UnitC2 (f : ℝ → ℝ) : Prop :=
  ∃ d e : ℝ → ℝ, ContinuousOn e seg ∧ ∀ x ∈ seg,
    HasDerivWithinAt f (d x) seg x ∧ HasDerivWithinAt d (e x) seg x ∧
    |f x| ≤ 1 ∧ |d x| ≤ 1 ∧ |e x| ≤ 1

/-- A continuous polygonal graph is covered by finitely many affine lines.
Conversely, deleting their pairwise intersections leaves intervals on which
a continuous selection cannot change lines. -/
def SplineOn (p : ℝ → ℝ) : Prop :=
  ContinuousOn p seg ∧ ∃ S : Finset (ℝ × ℝ), ∀ t ∈ seg,
    ∃ l ∈ S, p t = l.1 * t + l.2

def ScalarP (C α : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, UnitC2 f → ∀ L : ℕ, 1 ≤ L →
    ∃ p : ℝ → ℝ, SplineOn p ∧ (∀ x ∈ seg, |p x - f x| ≤ C / (L:ℝ)^4) ∧
    ∀ K : Set (V 2), IsCompact K → (∀ x ∈ K, x 0 ∈ seg) →
      ApproxOn α 2 L K (fun x => vec2 (x 0) (x 1 + p (x 0)))

/-- The scalar premise supplies one uniform constant across all slopes;
for a fixed slope, only its own component of this premise is needed. -/
def PlanarPremise : Prop := ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 → ScalarP C α

def UpperStatement : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
    ∀ f : Fin m → ℝ → ℝ, (∀ j, UnitC2 (f j)) → ∀ L : ℕ, 1 ≤ L →
      ∃ n : Net α 1 m, ExactWidth m n ∧ n.depth ≤ L ∧
        ∀ t ∈ seg, ∀ j, |n.eval (vec1 t) j - f j t| ≤ C / (L:ℝ)^4

def LowerStatement : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ c : ℝ, 0 < c ∧ ∃ f : Fin m → ℝ → ℝ,
    (∀ j, UnitC2 (f j)) ∧ ∀ α : ℝ, 0 < α → α < 1 → ∀ N : ℕ, N < m →
      ∀ n : Net α 1 m, BoundWidth N n →
        ∃ t ∈ seg, ∃ j, c ≤ |n.eval (vec1 t) j - f j t|

end CW4
