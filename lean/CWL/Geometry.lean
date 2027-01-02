import CW4.Basic

/-! Planar ReLU geometry. Widths zero and one are allowed; no padding, or
rank assumption on the affine maps, is required. -/

noncomputable section
namespace CWL
namespace Geometry

open CW4

/-- An affine parametrization; zero directions deliberately remain admissible. -/
structure Wire (h : ℕ) where
  base : V h
  dir : V h

def Wire.atParam {h : ℕ} (w : Wire h) (t : ℝ) : V h := t • w.dir + w.base

def Wire.push {i h : ℕ} (A : Aff i h) (w : Wire i) : Wire h :=
  ⟨A w.base, A.linear w.dir⟩

theorem Wire.push_atParam {i h : ℕ} (A : Aff i h) (w : Wire i) (t : ℝ) :
    (w.push A).atParam t = A (w.atParam t) := by
  have h := A.map_vadd w.base (t • w.dir)
  simpa [Wire.push, Wire.atParam, vadd_eq_add] using h.symm

def axis {h : ℕ} (j : Fin h) : Wire h := ⟨0, fun k => if k = j then 1 else 0⟩

@[simp] theorem axis_coord {h : ℕ} (j k : Fin h) (t : ℝ) :
    (axis j).atParam t k = if k = j then t else 0 := by
  by_cases e : k = j <;> simp [axis, Wire.atParam, Pi.add_apply, Pi.smul_apply, e]

/-- A point either sees the unmodified affine image, or is on one of the
coordinate axes. This includes all zero gates, and rank-deficient layers. -/
theorem relu_or_axis {h : ℕ} (hh : h ≤ 2) (y : V h) :
    act 0 y = y ∨ ∃ (j : Fin h) (t : ℝ), (axis j).atParam t = act 0 y := by
  interval_cases h
  · left; funext j; exact Fin.elim0 j
  · right; refine ⟨0, act 0 y 0, ?_⟩; funext j; fin_cases j; simp
  · by_cases h₀ : 0 ≤ y 0
    · by_cases h₁ : 0 ≤ y 1
      · left; funext j; fin_cases j <;>
          simp [act, rho, max_eq_left h₀, max_eq_left h₁]
      · right; refine ⟨0, act 0 y 0, ?_⟩; funext j; fin_cases j <;>
          simp [act, rho, max_eq_right (le_of_not_ge h₁)]
    · right; refine ⟨1, act 0 y 1, ?_⟩; funext j; fin_cases j <;>
        simp [act, rho, max_eq_right (le_of_not_ge h₀)]

/-- With ternary masks, a zero gate is a reset, not an untracked boundary.
Knowing its index suffices; across a layer there are no more than two axis labels. -/
theorem nonpos_gate_axis {h : ℕ} (hh : h ≤ 2) (y : V h)
    (off : ∃ k, y k ≤ 0) : ∃ (j : Fin h) (t : ℝ), (axis j).atParam t = act 0 y := by
  obtain ⟨k,hk⟩ := off
  interval_cases h
  · exact Fin.elim0 k
  · refine ⟨0, act 0 y 0, ?_⟩; funext j; fin_cases j; simp
  · fin_cases k
    · change y 0 ≤ 0 at hk
      refine ⟨1, act 0 y 1, ?_⟩; funext j; fin_cases j <;> simp [act, rho, max_eq_right hk]
    · change y 1 ≤ 0 at hk
      refine ⟨0, act 0 y 0, ?_⟩; funext j; fin_cases j <;> simp [act, rho, max_eq_right hk]

def Covers {h : ℕ} (ws : List (Wire h)) (y : V h) : Prop :=
  ∃ w ∈ ws, ∃ t, w.atParam t = y

/-- Retain line labels, even when carriers happen to coincide. -/
def stepWires {i h : ℕ} (A : Aff i h) (ws : List (Wire i)) : List (Wire h) :=
  ws.map (Wire.push A) ++ List.ofFn (axis (h := h))

@[simp] theorem stepWires_length {i h : ℕ} (A : Aff i h) (ws : List (Wire i)) :
    (stepWires A ws).length = ws.length + h := by simp [stepWires]

theorem stepWires_covers {i h : ℕ} (hh : h ≤ 2) (A : Aff i h)
    (ws : List (Wire i)) {x : V i} (hx : Covers ws x) :
    Covers (stepWires A ws) (act 0 (A x)) := by
  obtain ⟨w, hw, t, rfl⟩ := hx
  rcases relu_or_axis hh (A (w.atParam t)) with hp | ⟨j, s, he⟩
  · refine ⟨w.push A, ?_, t, ?_⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem hw)
    · rw [hp, Wire.push_atParam]
  · refine ⟨axis j, ?_, s, he⟩
    exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- An actual sequence of ReLU hidden layers, with varying dimensions ≤2. -/
inductive Prefix (i : ℕ) : ℕ → ℕ → Type
  | nil : Prefix i i 0
  | snoc {h k d} (p : Prefix i h d) (A : Aff h k) (hk : k ≤ 2) : Prefix i k (d+1)

def Prefix.eval {i h d : ℕ} (p : Prefix i h d) (x : V i) : V h :=
  match p with
  | .nil => x
  | .snoc q A _ => act 0 (A (q.eval x))

def Prefix.wires {i h d : ℕ} (p : Prefix i h d) (ws : List (Wire i)) :
    List (Wire h) :=
  match p with
  | .nil => ws
  | .snoc q A _ => stepWires A (q.wires ws)

theorem Prefix.wires_length {i h d} (p : Prefix i h d) (ws : List (Wire i)) :
    (p.wires ws).length ≤ ws.length + 2*d := by
  induction p with
  | nil => simp [Prefix.wires]
  | snoc q A hk ih => simp only [Prefix.wires, stepWires_length]; omega

theorem Prefix.eval_covers {i h d} (p : Prefix i h d) (ws : List (Wire i))
    {x : V i} (hx : Covers ws x) : Covers (p.wires ws) (p.eval x) := by
  induction p with
  | nil => exact hx
  | snoc q A hk ih => exact stepWires_covers hk A _ ih

def inputLine : Wire 1 := ⟨0, fun _ => 1⟩

theorem inputLine_covers (x : ℝ) : Covers [inputLine] (vec1 x) := by
  refine ⟨inputLine, by simp, x, ?_⟩
  funext j; simp [Wire.atParam, inputLine, vec1, Pi.add_apply, Pi.smul_apply]

/-- Prepending an initial hidden layer. The output affine map is never counted
as a hidden layer. -/
def Prefix.pre {i j h d : ℕ} (p : Prefix j h d) (A : Aff i j) (hj : j ≤ 2) :
    Prefix i h (d+1) :=
  match p with
  | .nil => .snoc .nil A hj
  | .snoc q C hk => .snoc (q.pre A hj) C hk

def Prefix.join {i h o d : ℕ} (p : Prefix i h d) (tail : Net 0 h o) : Net 0 i o :=
  match p with
  | .nil => tail
  | .snoc q A _ => q.join (.layer A tail)

theorem Prefix.join_pre {i j h o d} (p : Prefix j h d) (A : Aff i j) (hj : j ≤ 2)
    (tail : Net 0 h o) : (p.pre A hj).join tail = Net.layer A (p.join tail) := by
  induction p with
  | nil => rfl
  | snoc q C hk ih => exact ih (.layer C tail)

theorem Prefix.eval_join {i h o d} (p : Prefix i h d) (tail : Net 0 h o) (x : V i) :
    (p.join tail).eval x = tail.eval (p.eval x) := by
  induction p with
  | nil => rfl
  | snoc q A hk ih => exact ih (.layer A tail)

/-- Every chosen depth in the original, unmodified network admits an actual
prefix/suffix factorization, with the parameterized widths retained. -/
theorem splitAtDepth {i o : ℕ} (n : Net 0 i o) (hw : BoundWidth 2 n)
    (d : ℕ) (hd : d ≤ n.depth) :
    ∃ (h : ℕ) (p : Prefix i h d) (tail : Net 0 h o), p.join tail = n := by
  induction n generalizing d with
  | out A =>
    have hz : d = 0 := by simpa [Net.depth, Net.widths] using hd
    subst d; exact ⟨_, .nil, .out A, rfl⟩
  | @layer i j o A t ih =>
    cases d with
    | zero => exact ⟨_, .nil, .layer A t, rfl⟩
    | succ d =>
      have hj : j ≤ 2 := hw j (by simp [Net.widths])
      have ht : BoundWidth 2 t := fun k hk => hw k (by simp [Net.widths, hk])
      have hdt : d ≤ t.depth := by simpa [Net.depth, Net.widths] using hd
      obtain ⟨h,p,tail,hpt⟩ := ih ht d hdt
      exact ⟨h,p.pre A hj,tail,by rw [Prefix.join_pre,hpt]⟩

/-- The explicit canonical line family for every scalar-input hidden prefix.
The same family works simultaneously for every real input. -/
theorem hidden_line_cover {o : ℕ} (n : Net 0 1 o) (hw : BoundWidth 2 n)
    (d : ℕ) (hd : d ≤ n.depth) :
    ∃ (h : ℕ) (p : Prefix 1 h d) (tail : Net 0 h o) (ws : List (Wire h)),
      p.join tail = n ∧ ws.length ≤ 2*d+1 ∧ ∀ x : ℝ,
        Covers ws (p.eval (vec1 x)) ∧ n.eval (vec1 x) = tail.eval (p.eval (vec1 x)) := by
  obtain ⟨h,p,tail,hpt⟩ := splitAtDepth n hw d hd
  refine ⟨h,p,tail,p.wires [inputLine],hpt,?_,?_⟩
  · simpa [Nat.add_comm] using p.wires_length [inputLine]
  · intro x; exact ⟨p.eval_covers _ (inputLine_covers x), hpt ▸ p.eval_join tail (vec1 x)⟩


/-! Explicit arrangement witnesses. Even coincident lines are allowed in the
source list; only a genuinely non-collinear geometric turn consumes a crossing. -/

def cross (v w : V 2) : ℝ := v 0*w 1-v 1*w 0

def crossDen (e f : Wire 2) := cross e.dir f.dir

def crossNum (e f : Wire 2) := cross (f.base-e.base) f.dir

def crossPoint (e f : Wire 2) := e.atParam (crossNum e f / crossDen e f)

@[simp] theorem Wire.atParam_coord {h} (e : Wire h) (t : ℝ) (i : Fin h) :
    e.atParam t i = t*e.dir i+e.base i := by rfl

theorem Wire.crossing_parameter {e f : Wire 2} {s t : ℝ}
    (hit : e.atParam s = f.atParam t) (hd : crossDen e f ≠ 0) :
    s = crossNum e f / crossDen e f := by
  apply (eq_div_iff hd).2
  have hx := congrFun hit 0
  have hy := congrFun hit 1
  simp only [Wire.atParam_coord] at hx hy
  unfold crossNum crossDen cross
  simp only [Pi.sub_apply]
  linear_combination (f.dir 1) * hx - (f.dir 0)*hy

theorem Wire.crossing_eq {e f : Wire 2} {s t : ℝ}
    (hit : e.atParam s = f.atParam t) (hd : crossDen e f ≠ 0) :
    e.atParam s = crossPoint e f := by rw [Wire.crossing_parameter hit hd]; rfl

/-- Difference directions on the two affine lines have determinant equal
to their parameter increments times the determinant of the two line directions. -/
theorem secant_cross (e f : Wire 2) (r s t u : ℝ) :
    cross (e.atParam s-e.atParam r) (f.atParam u-f.atParam t) =
      (s-r)*(u-t)*crossDen e f := by
  simp only [crossDen, cross, Pi.sub_apply, Wire.atParam_coord]; ring

/-- A turn is given by three actual consecutive vertices, and the endpoints
of each adjacent edge have a common affine parameterization. -/
def IsTurnOf (ws : List (Wire 2)) (v : V 2) : Prop :=
  ∃ e ∈ ws, ∃ f ∈ ws, ∃ r s t u : ℝ,
    v = e.atParam s ∧ v = f.atParam t ∧
    cross (v-e.atParam r) (f.atParam u-v) ≠ 0

def turnCandidates (ws : List (Wire 2)) : List (V 2) :=
  ws.flatMap (fun e => ws.map (crossPoint e))

theorem turnCandidates_length (ws : List (Wire 2)) : (turnCandidates ws).length = ws.length^2 := by
  unfold turnCandidates
  have h (a b : List (Wire 2)) :
      (a.flatMap (fun e => b.map (crossPoint e))).length = a.length*b.length := by
    induction a with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul] <;> omega
  simpa [pow_two] using h ws ws

theorem turn_mem_candidates {ws : List (Wire 2)} {v : V 2} (hv : IsTurnOf ws v) :
    v ∈ turnCandidates ws := by
  obtain ⟨e,he,f,hf,r,s,t,u,h1,h2,hv⟩ := hv
  have h : e.atParam s = f.atParam t := h1.symm.trans h2
  have hd : crossDen e f ≠ 0 := by
    intro hz
    apply hv
    calc
      cross (v-e.atParam r) (f.atParam u-v)
          = cross (e.atParam s-e.atParam r) (f.atParam u-f.atParam t) := by
            rw [←h1,←h2]
      _ = 0 := by rw [secant_cross,hz,mul_zero]
  exact List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨f,hf,(h1.trans (Wire.crossing_eq h hd)).symm⟩⟩

/-- No combinatorial-history bound is assumed: this is the explicit finite
arrangement bound used to charge the corners of a simple retained arc. -/
theorem distinct_turns_le (ws : List (Wire 2)) {k : ℕ} (v : Fin k → V 2)
    (hinj : Function.Injective v) (hturn : ∀ j, IsTurnOf ws (v j)) : k ≤ ws.length^2 := by
  classical
  let T := (turnCandidates ws).toFinset
  let emb : Fin k ↪ T :=
    { toFun := fun j => ⟨v j, List.mem_toFinset.mpr (turn_mem_candidates (hturn j))⟩
      inj' := fun _ _ h => hinj (congrArg Subtype.val h) }
  calc
    k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ ≤ Fintype.card T := Fintype.card_le_of_embedding emb
    _ = T.card := Fintype.card_coe _
    _ ≤ (turnCandidates ws).length := List.toFinset_card_le _
    _ = ws.length^2 := turnCandidates_length _

#print axioms distinct_turns_le

#print axioms hidden_line_cover
end Geometry
end CWL
