import CWL.BlockCodes
import CWL.OrderedSigns

noncomputable section
namespace CWL
open Geometry

theorem Codes.determines {A B V : Type} {f : A → B} {g : A → V} {m : ℕ}
    (h : Codes f m) (read : ∀ a b, f a = f b → g a = g b) : Codes g m := by
  obtain ⟨tag,ht⟩ := h
  exact ⟨tag,fun a b e => read a b (ht a b e)⟩

theorem codes_from_tag {A B T : Type} [Fintype T] (f : A → B) (tag : A → T)
    (read : ∀ a b, tag a = tag b → f a = f b) : Codes f (Fintype.card T) :=
  ⟨fun a => Fintype.equivFin T (tag a),fun a b h => read a b ((Fintype.equivFin T).injective h)⟩

/-- At fixed history, group membership and rank may be arbitrary, but must be
the SAME maps for all remaining models. The physical coordinate may still vary freely. -/
structure CutLayout (I : Type) (T K : ℕ) where
  count : Fin T → ℕ
  le_count : ∀ j, count j ≤ K
  group : I → Fin T
  rank : (i : I) → Fin (count (group i))

def liftCut {m K : ℕ} (h : m ≤ K) (c : CutCode m) : CutCode K :=
  (Fin.castLE (Nat.succ_le_succ h) c.1,c.2)

theorem liftCut_injective {m K : ℕ} (h : m ≤ K) : Function.Injective (liftCut h) := by
  intro a b e
  exact Prod.ext (Fin.ext (congrArg (fun c : CutCode K => c.1.val) e))
    (congrArg (fun c : CutCode K => c.2) e)

/-- Two arbitrary affine coordinate gates on each support; the layout is
fixed, while slopes, intercepts and all ordered positions vary by model. -/
theorem ranked_two_gates {A I : Type} {T K : ℕ} (u : CutLayout I T K)
    (x : A → (j : Fin T) → Fin (u.count j) → ℝ)
    (order : ∀ a j, StrictMono (x a j))
    (slope bias : A → Fin T → Fin 2 → ℝ) :
    Codes (fun a => fun i : I => fun v : Fin 2 =>
      gateSign (slope a (u.group i) v * x a (u.group i) (u.rank i) + bias a (u.group i) v))
      ((4*(K+1))^(2*T)) := by
  classical
  have hats (a : A) (l : Fin T) (v : Fin 2) := affine_gate_code (x a l) (order a l) (slope a l v) (bias a l v)
  choose c hc using hats
  let tag (a : A) (l : Fin T) (v : Fin 2) : CutCode K := liftCut (u.le_count l) (c a l v)
  have cardTag : Fintype.card (Fin T → Fin 2 → CutCode K) = (4*(K+1))^(2*T) := by
    simp [CutCode, ← pow_mul, Nat.mul_comm]
  rw [← cardTag]
  apply codes_from_tag _ tag
  intro a b h
  funext i v
  have e := liftCut_injective (u.le_count (u.group i)) (congrFun (congrFun h (u.group i)) v)
  have ea := congrFun (hc a (u.group i) v) (u.rank i)
  have eb := congrFun (hc b (u.group i) v) (u.rank i)
  exact ea.symm.trans ((congrArg (fun c => cutSign c (u.rank i)) e).trans eb)

/-- Full block of post-reset histories: each step may choose a different
layout conditional on its predecessor. The first-reset information is held fixed. -/
theorem ordered_layer_product {A : Type} {H : ℕ → Type} (hist : (j : ℕ) → A → H j)
    (K k : ℕ) (hstart : Codes (hist 0) 1)
    (next : ∀ j < k, ∀ y : H j, ∃ T : ℕ, T ≤ 2*k ∧
      Codes (fun a : {a : A // hist j a = y} => hist (j+1) a.val) ((4*(K+1))^(2*T))) :
    Codes (hist k) ((4*(K+1))^(4*k^2)) := by
  have hh := codes_steps hist 1 ((4*(K+1))^(4*k)) k hstart (fun j hj y => by
    obtain ⟨T,hT,hs⟩ := next j hj y
    apply hs.mono (Nat.pow_le_pow_right (by omega : 1 ≤ 4*(K+1)) (by omega)))
  simpa [← Nat.pow_mul, Nat.pow_two, Nat.mul_assoc] using hh

end CWL
