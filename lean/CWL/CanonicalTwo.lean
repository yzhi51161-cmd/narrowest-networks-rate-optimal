import CWL.Branch
import CWL.Encoding

/-! Every bounded-width/depth scalar network is represented exactly, on the
closed unit interval, by a single rectangular two-channel parameter array
with exactly L hidden ReLU layers and a final affine readout. -/
noncomputable section
open CW4
namespace CWL

def inputTwo (x : ℝ) : Vec 2 := fun j => if j = 0 then x else 0

def identityRow (N : ℕ) : Row N := fun j r => match r with
  | none => 0
  | some i => if i = j then 1 else 0

theorem identity_affine {N} (y : Vec N) : affineStep (identityRow N) y = y := by
  classical
  ext j
  simp [affineStep,identityRow,ite_mul]

theorem relu_keeps_nonnegative {N} (y : Vec N) (hy : ∀ i, 0 ≤ y i) :
    coordAct 0 y = y := by
  funext i
  simp [coordAct,scalarAct,max_eq_left (hy i)]

theorem run_nonnegative {N} (W : ℕ → Row N) (y : Vec N) (hy : ∀ i, 0 ≤ y i) (k : ℕ) :
    ∀ i, 0 ≤ run 0 W y k i := by
  cases k with
  | zero => exact hy
  | succ k => intro i; simp [run, coordAct,scalarAct]

theorem extend_relu_run {N} (W : ℕ → Row N) (y : Vec N) (hy : ∀ i, 0 ≤ y i)
    (d t : ℕ) :
    run 0 (fun k => if k < d then W k else identityRow N) y (d+t) = run 0 W y d := by
  induction t with
  | zero =>
    apply run_congr
    intro k hk
    exact if_pos (by omega)
  | succ t ih =>
    change coordAct 0 (affineStep (if d+t < d then W (d+t) else identityRow N) _) = _
    rw [if_neg (by omega),identity_affine]
    exact (congrArg (coordAct 0) ih).trans (relu_keeps_nonnegative _ (run_nonnegative W y hy d))

def scalarTwo {L : ℕ} (w : Coord 2 L → ℝ) (x : ℝ) :=
  affineStep (weights w L) (run 0 (weights w) (inputTwo x) L) 0

theorem canonical_two {L : ℕ} (n : Net 0 1 1) (hb : BoundWidth 2 n) (hd : n.depth ≤ L) :
    ∃ w : Coord 2 L → ℝ, ∀ x ∈ seg, n.eval (vec1 x) 0 = scalarTwo w x := by
  let d := n.depth
  obtain ⟨W,hW⟩ := encodeNet n (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) hb
  let U : ℕ → Row 2 := fun k => if k < d then W k else identityRow 2
  let w : Coord 2 L → ℝ := fun p => (if p.1.val < L then U p.1.val else W d) p.2.1 p.2.2
  have hh (k : ℕ) (hk : k < L) : weights w k = U k := by
    funext j r; simp [weights,w,tick_val hk.le,hk]
  have endrow : weights w L = W d := by
    funext j r; simp [weights,w,tick_val]
  refine ⟨w,fun x hx => ?_⟩
  have hpos : ∀ j, 0 ≤ inputTwo x j := fun j => by
    by_cases h : j=0 <;> simp [inputTwo,h,hx.1]
  have hrun : run 0 U (inputTwo x) L = run 0 W (inputTwo x) d := by
    have := extend_relu_run W (inputTwo x) hpos d (L-d)
    have hdl : d ≤ L := hd
    rw [Nat.add_sub_of_le hdl] at this
    exact this
  have hin : restrictVec (by decide : 1 ≤ 2) (inputTwo x) = vec1 x := by
    funext i; fin_cases i; rfl
  have e := congrFun (hW (inputTwo x)) 0
  rw [hin] at e
  change n.eval (vec1 x) 0 = affineStep (weights w L) (run 0 (weights w) (inputTwo x) L) 0
  rw [endrow, run_congr _ _ U _ L hh, hrun]
  exact e.symm

end CWL
