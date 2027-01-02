import CW4.Pad
import CW4.CompImage

/-! Exact compact-set simulation of leaky activations by ordinary ReLU.
    The affine terminal maps of the gadgets merge into the next input map. -/
noncomputable section
namespace CW4
open Set

private theorem rho_convex (α x : ℝ) (_ha : 0 ≤ α) (hb : α ≤ 1) :
    rho α x = α*x + (1-α)*rho 0 x := by
  by_cases hx : 0 ≤ x
  · have hh : α*x ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) hx]
    simp [rho,max_eq_left hh,max_eq_left hx,zero_mul]
    ring
  · have hneg : x ≤ 0 := le_of_not_ge hx
    have hh : x ≤ α*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (neg_nonneg.mpr hneg)]
    simp [rho,max_eq_right hh,max_eq_right hneg]

/-- Only register k receives the leaky activation. -/
def activateOne (α : ℝ) {w : ℕ} (k : Fin w) (x : V w) : V w :=
  fun j => if j = k then rho α (x j) else x j

/-- One ordinary ReLU layer passes all shifted registers and reads one extra hinge. -/
private theorem activateOne_sim {w : ℕ} (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1)
    (k : Fin w) (K : Set (V w)) (hK : IsCompact K) :
    ∃ n : Net 0 w w, ExactWidth (w+1) n ∧ n.depth = 1 ∧
      EqOn n.eval (activateOne α k) K := by
  classical
  have hbnd (j : Fin w) : ∃ b : ℝ, ∀ x ∈ K, 0 ≤ x j + b := by
    obtain ⟨a,ha'⟩ := (hK.image (continuous_apply j)).bddBelow
    exact ⟨-a,fun x hx => by have h : a ≤ x j := ha' ⟨x,hx,rfl⟩; linarith⟩
  choose b hb' using hbnd
  let U : V w →ₗ[ℝ] V (w+1) := LinearMap.pi
    (Fin.lastCases (LinearMap.proj k) (fun j => LinearMap.proj j))
  let sh : V (w+1) := Fin.lastCases 0 b
  let A : Aff w (w+1) := U.toAffineMap + AffineMap.const ℝ _ sh
  let T : V (w+1) →ₗ[ℝ] V w := LinearMap.pi fun j =>
    if j = k then α • LinearMap.proj j.castSucc + (1-α) • LinearMap.proj (Fin.last w)
    else LinearMap.proj j.castSucc
  let c : V w := fun j => if j = k then -α*b j else -b j
  let B : Aff (w+1) w := T.toAffineMap + AffineMap.const ℝ _ c
  let n : Net 0 w w := .layer A (.out B)
  refine ⟨n,by simp [n,ExactWidth,Net.widths],rfl,?_⟩
  intro x hx
  funext j
  have hfirst (l : Fin w) : act 0 (A x) l.castSucc = x l + b l := by
    change rho 0 (A x l.castSucc) = _
    have hh : A x l.castSucc = x l + b l := by
      simp [A,U,sh,LinearMap.pi_apply,LinearMap.proj_apply]
    simp [hh,rho,zero_mul,max_eq_left (hb' l x hx)]
  have hlast : act 0 (A x) (Fin.last w) = rho 0 (x k) := by
    have hh : A x (Fin.last w) = x k := by
      simp [A,U,sh,LinearMap.pi_apply,LinearMap.proj_apply]
    simp [act,hh]
  change B (act 0 (A x)) j = activateOne α k x j
  by_cases hj : j = k
  · subst j
    simp [B,T,c,activateOne,LinearMap.pi_apply,LinearMap.proj_apply,hfirst,hlast,rho_convex α (x k) ha hb]
    ring
  · simp [B,T,c,activateOne,hj,LinearMap.pi_apply,LinearMap.proj_apply,hfirst]

/-- Activate the first k registers in order. -/
def activatePrefix (α : ℝ) {w : ℕ} (k : ℕ) (x : V w) : V w :=
  fun j => if j.val < k then rho α (x j) else x j

private theorem prefix_succ {w k : ℕ} (h : k < w) (α : ℝ) (x : V w) :
    activateOne α ⟨k,h⟩ (activatePrefix α k x) = activatePrefix α (k+1) x := by
  classical
  funext j
  by_cases hj : j = (⟨k,h⟩ : Fin w)
  · subst j; simp [activateOne,activatePrefix]
  · have hne : j.val ≠ k := fun e => hj (Fin.ext e)
    have hh : j.val < k+1 ↔ j.val < k := by omega
    simp [activateOne,activatePrefix,hj,hh]

private theorem activatePrefix_sim {w : ℕ} (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1)
    (K : Set (V w)) (hK : IsCompact K) (k : ℕ) (hk : k ≤ w) :
    ∃ n : Net 0 w w, ExactWidth (w+1) n ∧ n.depth = k ∧
      EqOn n.eval (activatePrefix α k) K := by
  induction k with
  | zero =>
    exact ⟨.out (AffineMap.id ℝ _),by simp [ExactWidth,Net.widths],rfl,
      fun x _ => by funext j; simp [Net.eval,activatePrefix]⟩
  | succ k ih =>
    obtain ⟨p,hpw,hpd,hp⟩ := ih (by omega)
    have hkw : k < w := by omega
    obtain ⟨q,hqw,hqd,hq⟩ := activateOne_sim α ha hb ⟨k,hkw⟩
      (p.eval '' K) (hK.image p.continuous_eval)
    refine ⟨p.thenNet q,?_,by simp [hpd,hqd],?_⟩
    · intro d hd
      rw [Net.widths_thenNet,List.mem_append] at hd
      exact hd.elim (hpw d) (hqw d)
    · intro x hx
      rw [Net.eval_thenNet,hq ⟨x,hx,rfl⟩,hp hx,prefix_succ hkw]

/-- Simulate a leaky activation in exactly w hidden layers, each of width w+1. -/
theorem act_relu_sim {w : ℕ} (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1)
    (K : Set (V w)) (hK : IsCompact K) :
    ∃ n : Net 0 w w, ExactWidth (w+1) n ∧ n.depth = w ∧
      EqOn n.eval (act α) K := by
  obtain ⟨p,hpw,hpd,hp⟩ := activatePrefix_sim α ha hb K hK w le_rfl
  refine ⟨p,hpw,hpd,fun x hx => (hp hx).trans ?_⟩
  funext j
  simp [activatePrefix,act,j.isLt]

/-- Exact simulation on any compact set, with no extra hidden layers.
    This holds also for w=0 (then all original hidden layers have width zero). -/
theorem Net.relu_sim {α : ℝ} {i o w : ℕ} (n : Net α i o)
    (ha : 0 ≤ α) (hb : α ≤ 1) (hn : BoundWidth w n)
    (K : Set (V i)) (hK : IsCompact K) :
    ∃ q : Net 0 i o, ExactWidth (w+1) q ∧ q.depth = w*n.depth ∧
      EqOn q.eval n.eval K := by
  induction n with
  | out A =>
    exact ⟨.out A,by simp [ExactWidth,Net.widths],by simp [Net.depth,Net.widths],fun _ _ => rfl⟩
  | @layer i h o A t ih =>
    have hh : h ≤ w := hn h (by simp [Net.widths])
    have ht : BoundWidth w t := fun d hd => hn d (by simp [Net.widths,hd])
    let A' : Aff i w := (zeroPadLin h w).toAffineMap.comp A
    obtain ⟨p,hpw,hpd,hp⟩ := act_relu_sim α ha hb (A' '' K)
      (hK.image A'.continuous_of_finiteDimensional)
    let s : Net 0 i h := (p.pre A').thenNet (.out (unpadLin hh).toAffineMap)
    have hs : EqOn s.eval (fun x => act α (A x)) K := by
      intro x hx
      simp only [s,Net.eval_thenNet,Net.eval_pre,Net.eval,LinearMap.coe_toAffineMap]
      rw [hp (show A' x ∈ A' '' K from ⟨x,hx,rfl⟩)]
      exact unpad_act_pad hh α (A x)
    obtain ⟨r,hrw,hrd,hr⟩ := ih ht (s.eval '' K) (hK.image s.continuous_eval)
    refine ⟨s.thenNet r,?_,?_,?_⟩
    · intro d hd
      rw [Net.widths_thenNet,List.mem_append] at hd
      rcases hd with hds | hdr
      · apply hpw d
        simpa [s,Net.widths] using hds
      · exact hrw d hdr
    · have hsd : s.depth = w := by
        simpa [s,Net.depth,Net.widths] using hpd
      rw [Net.depth_thenNet,hsd,hrd]
      change w + w*t.depth = w*(t.depth+1)
      rw [Nat.mul_succ,add_comm]
    · intro x hx
      rw [Net.eval_thenNet,hr ⟨x,hx,rfl⟩,hs hx]
      rfl

#print axioms CW4.Net.relu_sim
end CW4
