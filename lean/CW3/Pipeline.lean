import CW3.FrontNet
import CW3.DecodeNet
import CW3.UnfoldNet

/-! End-to-end physical compilation. The first traversal preserves the address;
the second traversal of the same code preserves the recovered phase. No output is
read from a hidden skip connection. -/
noncomputable section
namespace CW3.Pipeline
open CW4

def payload (z : ℝ) : ℝ := 6*(z-1/2)+1/2

def phaseRaw (ops : List DM.BitOp) (Z z₀ : ℝ) : ℝ :=
  Z-payload ((CW4.tent^[ops.length]) z₀)

def qRaw (ops : List DM.BitOp) (c p z : ℝ) : ℝ :=
  p+payload (DM.scan c p ops z)

/-- Scalar output at arbitrary (even invalid) initial and replayed codes. -/
def evaluate (n : ℕ) (c G : ℝ) (b : ℕ → ℝ) (ops : List DM.BitOp)
    (Z z₀ z₂ : ℝ) : ℝ :=
  let p := phaseRaw ops Z z₀
  let Q := qRaw ops c p z₂
  let S := Unfold.run G b (Q, DecNet.psi p) (n-1)
  S.1 - 2*S.2/(n:ℝ)

def address (n : ℕ) (τ μ : ℝ) (b : ℕ → ℝ) (x : ℝ) :=
  Front.poly (Front.xnode n τ) (Front.znode b μ) (2*n-2) (Front.scaled τ x)

def code0 (n : ℕ) (τ μ : ℝ) (b : ℕ → ℝ) (E : ℕ → ℝ → ℝ) (x : ℝ) :=
  Front.poly (Front.xnode n τ) (Front.cnode b μ E) (2*n-2) (Front.scaled τ x)

def reload (n : ℕ) (μ : ℝ) (b : ℕ → ℝ) (E : ℕ → ℝ → ℝ) (Z : ℝ) :=
  Front.poly (Front.znode b μ) (Front.cnode b μ E) (2*n-2) Z

def value (n : ℕ) (c G τ μ : ℝ) (b : ℕ → ℝ) (E : ℕ → ℝ → ℝ)
    (ops : List DM.BitOp) (x : ℝ) : ℝ :=
  let Z := address n τ μ b x
  evaluate n c G b ops Z (code0 n τ μ b E x) (reload n μ b E Z)

def phaseMap : Aff 2 2 := DecNet.r2 ![1,1] ![-6,0] ![5/2,0]
def addressMap : Aff 2 2 := DecNet.r2 ![1,1] ![6,0] ![-5/2,0]
def outMap (n : ℕ) : Aff 2 1 := DecNet.r2 ![1] ![-2/(n:ℝ)] 0

theorem phaseMap_apply (x : V 2) : phaseMap x = vec2 (x 0 - payload (x 1)) (x 0) := by
  funext i; fin_cases i <;> simp [phaseMap,DecNet.r2,vec2,payload] <;> ring

theorem addressMap_apply (x : V 2) : addressMap x = vec2 (x 0 + payload (x 1)) (x 0) := by
  funext i; fin_cases i <;> simp [addressMap,DecNet.r2,vec2,payload] <;> ring

theorem outMap_apply (n : ℕ) (x : V 2) : outMap n x = vec1 (x 0-2*x 1/(n:ℝ)) := by
  funext i; fin_cases i <;> simp [outMap,DecNet.r2,vec1,div_eq_mul_inv] <;> ring

/-- At most (2n−2) layers for each of two loads, one plus three layers per
bit, four phase-mask layers, and two layers per row boundary. -/
theorem compiles_value (n : ℕ) (c G τ μ : ℝ) (b : ℕ → ℝ) (E : ℕ → ℝ → ℝ)
    (ops : List DM.BitOp) (hn : 0 < n) (ht : 0<τ) (hgap : 2*τ<1/(n:ℝ))
    (hμ : 0<μ) (hb : ∀ j<n, b j+2*μ < b (j+1)) :
    Compiles (2*(2*n-2)+4*ops.length+4+2*(n-1))
      (fun x : V 1 => vec1 (value n c G τ μ b E ops (x 0))) := by
  have H₀ := Front.compiles_initial (μ:=μ) hn ht hgap b E
  have H₁ := H₀.seq (DecNet.compiles_plain ops.length)
  have H₂ := H₁.seq (Compiles.affine phaseMap)
  have H₃ := H₂.seq (Front.compiles_reload (Front.cnode b μ E)
    (Front.znode_inc hn hμ hb))
  have H₄ := H₃.seq (DecNet.compiles_scan c ops)
  have H₅ := H₄.seq (Compiles.affine addressMap)
  have H₆ := H₅.seq DecNet.compiles_psi
  have H₇ := H₆.seq (Unfold.comp_run G b (n-1))
  have H₈ := H₇.seq (Compiles.affine (outMap n))
  apply (H₈.mono (e:=2*(2*n-2)+4*ops.length+4+2*(n-1)) (by omega)).congr
  funext x
  simp only [Function.comp_apply,outMap_apply,Unfold.vecOf,Unfold.pairOf,
    addressMap_apply,phaseMap_apply] <;> rfl

/-- Exact layer count of the displayed compiler budget for nonempty grids. -/
theorem physical_count {n m : ℕ} {ops : List DM.BitOp}
    (hn : 0 < n) (hm : 0 < m) (hk : ops.length=3*(m-1)) :
    2*(2*n-2)+4*ops.length+4+2*(n-1) = 6*n+12*m-14 := by omega

theorem physical_budget {n m : ℕ} {ops : List DM.BitOp}
    (hn : 0 < n) (hk : ops.length=3*(m-1)) :
    2*(2*n-2)+4*ops.length+4+2*(n-1) ≤ 6*n+12*m := by omega

end CW3.Pipeline
