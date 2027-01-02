import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

noncomputable section

namespace CW2

abbrev Point := ℝ × ℝ

def rho (α t : ℝ) : ℝ := max t (α*t)

theorem rho_of_nonneg {α t : ℝ} (ha : α ≤ 1) (ht : 0 ≤ t) : rho α t = t := by
  apply max_eq_left
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) ht]

theorem rho_of_nonpos {α t : ℝ} (ha : α ≤ 1) (ht : t ≤ 0) : rho α t = α*t := by
  apply max_eq_right
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (neg_nonneg.mpr ht)]

theorem rho_flip {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ 1) (t : ℝ) :
    rho α (-(rho α t)) = -(α*t) := by
  rcases le_total 0 t with h | h
  · rw [rho_of_nonneg hb h, rho_of_nonpos hb (by linarith)]; ring
  · rw [rho_of_nonpos hb h, rho_of_nonneg hb (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha h])]

theorem rho_extract {α : ℝ} (ha : α ≤ 1) (t : ℝ) :
    rho α t - α*t = (1-α)*max t 0 := by
  rcases le_total 0 t with h | h
  · rw [rho_of_nonneg ha h, max_eq_left h]; ring
  · rw [rho_of_nonpos ha h, max_eq_right h]; ring

/-- Two real weights per row and one bias; zero weights are allowed. -/
structure Affine where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  u : ℝ
  v : ℝ

namespace Affine
def run (A : Affine) (x : Point) : Point :=
  (A.a*x.1+A.b*x.2+A.u, A.c*x.1+A.d*x.2+A.v)

def ident : Affine := ⟨1,0,0,1,0,0⟩
def swap : Affine := ⟨0,1,1,0,0,0⟩

def after (A B : Affine) : Affine :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,
   A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d,
   A.a*B.u+A.b*B.v+A.u,A.c*B.u+A.d*B.v+A.v⟩

@[simp] theorem run_after (A B : Affine) (x : Point) :
    (A.after B).run x = A.run (B.run x) := by
  apply Prod.ext <;> dsimp [after,run] <;> ring

@[simp] theorem run_ident (x : Point) : ident.run x = x := by
  simp [ident,run]

@[simp] theorem run_swap (x : Point) : swap.run x = (x.2,x.1) := by
  simp [swap,run]

theorem continuous_run (A : Affine) : Continuous A.run := by
  unfold run; fun_prop
end Affine

/-- An ordinary, adjacent-layer network: a terminal affine output, or an
affine map followed by two fixed-slope activations feeding the rest. -/
inductive Net where
  | out (A : Affine)
  | layer (A : Affine) (rest : Net)

namespace Net
def depth : Net → ℕ
  | .out _ => 0
  | .layer _ r => r.depth+1

def eval (α : ℝ) : Net → Point → Point
  | .out A, x => A.run x
  | .layer A r, x => r.eval α (rho α (A.run x).1, rho α (A.run x).2)

def pre (A : Affine) : Net → Net
  | .out B => .out (B.after A)
  | .layer B r => .layer (B.after A) r

@[simp] theorem pre_depth (A : Affine) (N : Net) : (pre A N).depth = N.depth := by
  cases N <;> rfl

@[simp] theorem pre_eval (α : ℝ) (A : Affine) (N : Net) (x : Point) :
    (pre A N).eval α x = N.eval α (A.run x) := by
  cases N <;> simp [pre,eval]

/-- Evaluation order: first left argument, then right argument. -/
def seq : Net → Net → Net
  | .out A, M => pre A M
  | .layer A N, M => .layer A (seq N M)

@[simp] theorem seq_depth (N M : Net) :
    (seq N M).depth = N.depth+M.depth := by
  induction N with
  | out A => simp [seq,depth]
  | layer A N ih => simp only [seq,depth,ih]; omega

@[simp] theorem seq_eval (α : ℝ) (N M : Net) (x : Point) :
    (seq N M).eval α x = M.eval α (N.eval α x) := by
  induction N generalizing x with
  | out A => simp [seq,eval]
  | layer A N ih => simp only [seq,eval,ih]

theorem continuous_eval (α : ℝ) (N : Net) : Continuous (N.eval α) := by
  induction N with
  | out A => exact A.continuous_run
  | layer A N ih =>
    apply ih.comp
    unfold rho Affine.run; fun_prop
end Net

/-- Exact realization on arbitrary compact sets; depth bound is chosen first. -/
def Compiles (α : ℝ) (d : ℕ) (F : Point → Point) : Prop :=
  ∀ K : Set Point, IsCompact K → ∃ N : Net, N.depth ≤ d ∧ Set.EqOn (N.eval α) F K

theorem compiles_affine (α : ℝ) (A : Affine) : Compiles α 0 A.run :=
  fun _ _ => ⟨.out A, Nat.le_refl _, fun _ _ => rfl⟩

theorem compiles_mono {α : ℝ} {a b : ℕ} {F : Point → Point}
    (h : Compiles α a F) (hab : a ≤ b) : Compiles α b F := by
  intro K hK
  obtain ⟨N,hN,he⟩ := h K hK
  exact ⟨N,hN.trans hab,he⟩

theorem compiles_seq {α : ℝ} {a b : ℕ} {F G : Point → Point}
    (hf : Compiles α a F) (hg : Compiles α b G) :
    Compiles α (a+b) (G ∘ F) := by
  intro K hK
  obtain ⟨N,hN,he⟩ := hf K hK
  obtain ⟨M,hM,hm⟩ := hg ((N.eval α) '' K) (hK.image (N.continuous_eval α))
  refine ⟨N.seq M,by simpa using Nat.add_le_add hN hM,?_⟩
  intro x hx
  rw [Net.seq_eval, hm ⟨x,hx,rfl⟩, he hx]
  rfl

/-- A bias makes one coordinate pass unchanged by the activation on a compact. -/
theorem exists_bias (K : Set Point) (hK : IsCompact K) (g : Point → ℝ)
    (hg : Continuous g) : ∃ b : ℝ, ∀ x ∈ K, 0 ≤ g x+b := by
  obtain ⟨b,hb⟩ := (hK.image hg).bddBelow
  exact ⟨-b, fun x hx => by have := hb (Set.mem_image_of_mem g hx); linarith⟩

def hingeY (t k : ℝ) (z : Point) : Point := (z.1,z.2+k*max (z.1-t) 0)
def hingeX (t k : ℝ) (z : Point) : Point := (z.1+k*max (z.2-t) 0,z.2)

theorem compiles_hingeY {α : ℝ} (ha : 0 < α) (hb : α < 1) (t k : ℝ) :
    Compiles α 2 (hingeY t k) := by
  intro K hK
  let s := k/(1-α)
  obtain ⟨b,hB⟩ := exists_bias K hK Prod.snd continuous_snd
  obtain ⟨c,hC⟩ := exists_bias K hK (fun z => z.2+s*rho α (z.1-t)) (by
    unfold rho; fun_prop)
  let N : Net := .layer ⟨1,0,0,1,-t,b⟩
    (.layer ⟨-1,0,s,1,0,c-b⟩ (.out ⟨-(1/α),0,s,1,t,-c⟩))
  refine ⟨N,by rfl,?_⟩
  intro z hz
  have hfirst : rho α (z.2+b) = z.2+b := rho_of_nonneg hb.le (hB z hz)
  have hsecond : rho α (s*rho α (z.1-t) + (z.2+b) + (c-b)) =
      s*rho α (z.1-t) + (z.2+b) + (c-b) := by
    apply rho_of_nonneg hb.le; linarith [hC z hz]
  have hex := rho_extract hb.le (z.1-t)
  simp only [N, Net.eval, Affine.run, one_mul, zero_mul, add_zero, zero_add,
    neg_one_mul, ← sub_eq_add_neg, hfirst, hsecond, rho_flip ha.le hb.le,hingeY]
  apply Prod.ext <;> dsimp
  · field_simp; ring
  · calc
      _ = z.2 + s * (rho α (z.1-t) - α*(z.1-t)) := by ring
      _ = _ := by rw [hex]; dsimp [s]; field_simp [ne_of_gt (sub_pos.mpr hb)]

theorem compiles_hingeX {α : ℝ} (ha : 0 < α) (hb : α < 1) (t k : ℝ) :
    Compiles α 2 (hingeX t k) := by
  have h := compiles_seq (compiles_seq (compiles_affine α Affine.swap)
    (compiles_hingeY ha hb t k)) (compiles_affine α Affine.swap)
  simpa only [Nat.zero_add, Nat.add_zero] using (show Compiles α ((0+2)+0) (hingeX t k) by
    convert h using 1
    funext x; simp [hingeX,Function.comp_def,hingeY])

end CW2
