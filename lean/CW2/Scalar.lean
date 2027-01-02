import CW2.Network

noncomputable section
namespace CW2

/-- An affine map ℝ → ℝ², with exactly two outputs. -/
structure AffineIn where
  a : ℝ
  c : ℝ
  u : ℝ
  v : ℝ

def AffineIn.run (A : AffineIn) (x : ℝ) : Point := (A.a*x+A.u,A.c*x+A.v)

/-- An affine map ℝ² → ℝ, with exactly two input weights. -/
structure AffineOut where
  a : ℝ
  b : ℝ
  u : ℝ

def AffineOut.run (A : AffineOut) (x : Point) : ℝ := A.a*x.1+A.b*x.2+A.u

inductive ScalarTail where
  | out (A : AffineOut)
  | layer (A : Affine) (rest : ScalarTail)

def ScalarTail.eval (α : ℝ) : ScalarTail → Point → ℝ
  | .out A, x => A.run x
  | .layer A t, x => t.eval α (rho α (A.run x).1,rho α (A.run x).2)

def ScalarTail.depth : ScalarTail → ℕ
  | .out _ => 0
  | .layer _ t => t.depth+1

inductive ScalarNet where
  | affine (a b : ℝ)
  | hidden (A : AffineIn) (t : ScalarTail)

def ScalarNet.eval (α : ℝ) : ScalarNet → ℝ → ℝ
  | .affine a b, x => a*x+b
  | .hidden A t, x => t.eval α (rho α (A.run x).1,rho α (A.run x).2)

def ScalarNet.depth : ScalarNet → ℕ
  | .affine _ _ => 0
  | .hidden _ t => t.depth+1

def Net.projectY : Net → ScalarTail
  | .out A => .out ⟨A.c,A.d,A.v⟩
  | .layer A N => .layer A N.projectY

@[simp] theorem Net.projectY_depth (N : Net) : N.projectY.depth = N.depth := by
  induction N with
  | out A => rfl
  | layer A N ih => simp [Net.projectY,ScalarTail.depth,Net.depth,ih]

@[simp] theorem Net.projectY_eval (α : ℝ) (N : Net) (z : Point) :
    N.projectY.eval α z = (N.eval α z).2 := by
  induction N generalizing z with
  | out A => rfl
  | layer A N ih => simp only [Net.projectY,ScalarTail.eval,Net.eval,ih]

/-- Restrict the input to (x,0), then keep the second output. Neither
operation introduces an additional hidden neuron or an additional layer. -/
def Net.scalarSlice : Net → ScalarNet
  | .out A => .affine A.c A.v
  | .layer A N => .hidden ⟨A.a,A.c,A.u,A.v⟩ N.projectY

@[simp] theorem Net.scalarSlice_depth (N : Net) : N.scalarSlice.depth = N.depth := by
  cases N <;> simp [Net.scalarSlice,ScalarNet.depth,Net.depth]

@[simp] theorem Net.scalarSlice_eval (α : ℝ) (N : Net) (x : ℝ) :
    N.scalarSlice.eval α x = (N.eval α (x,0)).2 := by
  cases N with
  | out A => simp [Net.scalarSlice,ScalarNet.eval,Net.eval,Affine.run]
  | layer A N => simp [Net.scalarSlice,ScalarNet.eval,Net.eval,Affine.run,AffineIn.run]

/-- The scalar approximation loses only the separately chosen implementation
tolerance of the shear. -/
theorem scalar_from_shear {α E δ : ℝ} {L : ℕ} {f P : ℝ → ℝ} {K : Set ℝ}
    (hP : ∀ x∈K, |P x-f x| ≤ E) (N : Net) (hd : N.depth ≤ L)
    (hN : ∀ x∈K, |(N.eval α (x,0)).2-P x| < δ) :
    ∃ φ : ScalarNet, φ.depth ≤ L ∧ ∀ x∈K, |φ.eval α x-f x| < E+δ := by
  refine ⟨N.scalarSlice,by simpa using hd,?_⟩
  intro x hx
  simp only [Net.scalarSlice_eval]
  calc
    _ = |((N.eval α (x,0)).2-P x)+(P x-f x)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ < E+δ := by linarith [hP x hx,hN x hx]

end CW2
