import CW3.Sweep
import CW3.Front
import CW3.DecoderRows

noncomputable section
namespace CW3.Front
open CW4

def terms (a b c : ℕ → ℝ) (k : ℕ) : List HingeTerm :=
  (List.range k).map fun i => ⟨a (i+1), jumps a b i, jumps a c i⟩

@[simp] theorem terms_length (a b c : ℕ → ℝ) (k : ℕ) : (terms a b c k).length=k := by simp [terms]

theorem terms_sorted {a : ℕ → ℝ} (b c : ℕ → ℝ) {k : ℕ} (ha : Inc a k) :
    (terms a b c k).Pairwise fun t u => t.q ≤ u.q := by
  rw [terms,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.pairwise_le_range (n:=k))
  intro i j _ hj hij
  have hh := List.mem_range.mp hj
  exact inc_le ha (Nat.succ_le_succ hij) (by omega)

theorem sums (a b c : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    affinePiece a b 0 s + sumA s (terms a b c k) = poly a b k s ∧
    affinePiece a c 0 s + sumB s (terms a b c k) = poly a c k s := by
  induction k with
  | zero => simp [terms,sumA,sumB,poly]
  | succ k ih =>
    have ht : terms a b c (k+1) = (terms a b c k) ++ [⟨a (k+1),jumps a b k,jumps a c k⟩] := by
      simp [terms,List.range_succ]
    rw [ht]; simp only [sumA,sumB,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero, poly]
    unfold sumA sumB at ih
    constructor
    · rw [← add_assoc,ih.1]; rfl
    · rw [← add_assoc,ih.2]; rfl

def pairRead : Aff 3 2 := DecNet.r3 ![1,0] ![0,1] 0 0

theorem pairRead_apply (v : V 3) : pairRead v = vec2 (v 0) (v 1) := by
  funext j; fin_cases j <;> simp [pairRead, DecNet.r3,vec2]

def seed (a b c : ℕ → ℝ) : Aff 1 3 :=
  affRows ![![slope a b 0],![slope a c 0],![1]]
    ![b 0 - slope a b 0*a 0, c 0-slope a c 0*a 0,0]

theorem seed_eval (a b c : ℕ → ℝ) (x : V 1) :
    seed a b c x = vec3 (affinePiece a b 0 (x 0)) (affinePiece a c 0 (x 0)) (x 0-0) := by
  funext j; fin_cases j <;> simp [seed,affinePiece,vec3,Fin.sum_univ_one] <;> ring

theorem compiles_pair {a : ℕ → ℝ} (b c : ℕ → ℝ) {k : ℕ} (ha : Inc a k) :
    Compiles k (fun x : V 1 => vec2 (poly a b k (x 0)) (poly a c k (x 0))) := by
  let F := seed a b c
  let ts := terms a b c k
  have h := ((Compiles.affine F).seq (compiles_sweep 0 ts)).seq (Compiles.affine pairRead)
  simp only [ts,terms_length,zero_add,add_zero] at h
  apply h.congr
  funext x
  rw [Function.comp_apply,pairRead_apply,Function.comp_apply, show F x = _ from seed_eval _ _ _ _]
  have H := sweep_correct 0 (x 0) (terms a b c k) (affinePiece a b 0 (x 0))
    (affinePiece a c 0 (x 0)) (terms_sorted b c ha)
  have S := sums a b c k (x 0)
  rw [H.1,H.2,S.1,S.2]

def reSeed (a c : ℕ → ℝ) : Aff 2 3 :=
  DecNet.r2 ![1,0,0] ![0,slope a c 0,1] ![0,c 0-slope a c 0*a 0,0]
theorem reSeed_eval (a c : ℕ → ℝ) (x : V 2) :
    reSeed a c x = vec3 (x 0) (affinePiece a c 0 (x 1)) (x 1-0) := by
  funext j; fin_cases j <;> simp [reSeed,DecNet.r2,affinePiece,vec3] <;> ring

theorem sumA_zero (a c : ℕ → ℝ) (k : ℕ) (s : ℝ) :
    sumA s (terms a (fun _ => 0) c k) = 0 := by
  simp [sumA,terms,jumps,slope,Function.comp_def]

theorem compiles_reload {a : ℕ → ℝ} (c : ℕ → ℝ) {k : ℕ} (ha : Inc a k) :
    Compiles k (fun x : V 2 => vec2 (x 0) (poly a c k (x 1))) := by
  let F := reSeed a c
  let ts := terms a (fun _ => 0) c k
  have h := ((Compiles.affine F).seq (compiles_sweep 0 ts)).seq (Compiles.affine pairRead)
  simp only [ts,terms_length,zero_add,add_zero] at h
  apply h.congr
  funext x
  rw [Function.comp_apply,pairRead_apply,Function.comp_apply, show F x = _ from reSeed_eval _ _ _]
  have H := sweep_correct 0 (x 1) (terms a (fun _ => 0) c k) (x 0)
    (affinePiece a c 0 (x 1)) (terms_sorted _ c ha)
  have S := sums a (fun _ => 0) c k (x 1)
  rw [H.1,H.2,sumA_zero,add_zero,S.2]

def scaler (τ : ℝ) : Aff 1 1 := affRows ![![1-2*τ]] ![τ]
theorem scaler_zero (τ : ℝ) (x : V 1) : scaler τ x 0 = scaled τ (x 0) := by
  simp [scaler,scaled,Fin.sum_univ_one]

theorem compiles_initial {n : ℕ} (hn : 0<n) {τ μ : ℝ}
    (ht : 0<τ) (hg : 2*τ<1/(n:ℝ)) (b : ℕ → ℝ) (E : ℕ → ℝ → ℝ) :
    Compiles (2*n-2) (fun x : V 1 => vec2
      (poly (xnode n τ) (znode b μ) (2*n-2) (scaled τ (x 0)))
      (poly (xnode n τ) (cnode b μ E) (2*n-2) (scaled τ (x 0)))) := by
  have H := (Compiles.affine (scaler τ)).seq (compiles_pair (znode b μ)
    (cnode b μ E) (xnode_inc hn ht hg (2*n-2)))
  simpa only [zero_add,Function.comp_def,scaler_zero] using H

end CW3.Front
