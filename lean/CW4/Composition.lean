import CW4.Basic

noncomputable section
namespace CW4
open Set
open Metric

theorem vec_dist_lt {n : ℕ} {x y : V n} {r : ℝ} (hr : 0 < r) :
    dist x y < r ↔ ∀ j, |x j - y j| < r := by
  rw [dist_eq_norm, pi_norm_lt_iff hr]
  simp [Real.norm_eq_abs]

theorem ApproxOn.mono_depth {i o w d e : ℕ} {α : ℝ} {K : Set (V i)} {F : V i → V o}
    (h : ApproxOn α w d K F) (hle : d ≤ e) : ApproxOn α w e K F := by
  intro ε hε
  obtain ⟨n, hw, hd, h⟩ := h ε hε
  exact ⟨n, hw, hd.trans hle, h⟩

theorem ApproxOn.mono_set {i o w d : ℕ} {α : ℝ} {K K' : Set (V i)} {F : V i → V o}
    (h : ApproxOn α w d K F) (hs : K' ⊆ K) : ApproxOn α w d K' F := by
  intro ε hε
  obtain ⟨n, hw, hd, h⟩ := h ε hε
  exact ⟨n, hw, hd, fun x hx j => h x (hs hx) j⟩

theorem ApproxOn.affine {i o w : ℕ} {α : ℝ} {K : Set (V i)} (A : Aff i o) :
    ApproxOn α w 0 K A := by
  intro ε hε
  exact ⟨Net.out A, by simp [ExactWidth, Net.widths], by rfl,
    fun x hx j => by simpa [Net.eval] using hε⟩

theorem ApproxOn.limit {i o w d : ℕ} {α : ℝ} {K : Set (V i)} {F : V i → V o}
    (h : ∀ ε > 0, ∃ G : V i → V o, ApproxOn α w d K G ∧
      ∀ x ∈ K, ∀ j, |G x j - F x j| < ε) : ApproxOn α w d K F := by
  intro ε hε
  obtain ⟨G, hG, hclose⟩ := h (ε/2) (by positivity)
  obtain ⟨n, hw, hd, hn⟩ := hG (ε/2) (by positivity)
  refine ⟨n, hw, hd, fun x hx j => ?_⟩
  rw [show n.eval x j - F x j = (n.eval x j - G x j) + (G x j - F x j) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith [hn x hx j, hclose x hx j])

theorem ApproxOn.comp {i j o w d e : ℕ} {α : ℝ} {K : Set (V i)} {K' : Set (V j)}
    {F : V i → V j} {G : V j → V o} (hF : ApproxOn α w d K F)
    (hG : ApproxOn α w e K' G) (hK' : IsCompact K') (hc : ContinuousOn G K')
    (hbuffer : ∃ r > 0, ∀ x ∈ K, Metric.ball (F x) r ⊆ K') :
    ApproxOn α w (d+e) K (G ∘ F) := by
  intro ε hε
  obtain ⟨r, hr, hball⟩ := hbuffer
  obtain ⟨s, hs, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK'.uniformContinuousOn_of_continuous hc) (ε/2) (by positivity)
  have hmin : 0 < min r s := lt_min hr hs
  obtain ⟨p, hpw, hpd, hp⟩ := hF (min r s) hmin
  obtain ⟨q, hqw, hqd, hq⟩ := hG (ε/2) (by positivity)
  refine ⟨p.thenNet q, ?_, ?_, fun x hx k => ?_⟩
  · intro v hv
    rw [Net.widths_thenNet, List.mem_append] at hv
    exact hv.elim (hpw v) (hqw v)
  · rw [Net.depth_thenNet]; omega
  · have hdist := (vec_dist_lt hmin).mpr (hp x hx)
    have hpx : p.eval x ∈ K' := hball x hx (lt_of_lt_of_le hdist (min_le_left _ _))
    have hfx : F x ∈ K' := hball x hx (Metric.mem_ball_self hr)
    have hgdist := huc (p.eval x) hpx (F x) hfx
      (lt_of_lt_of_le hdist (min_le_right _ _))
    have hgc := (vec_dist_lt (by positivity : 0 < ε/2)).mp hgdist k
    rw [Net.eval_thenNet, Function.comp_apply,
      show q.eval (p.eval x) k - G (F x) k =
        (q.eval (p.eval x) k - G (p.eval x) k) + (G (p.eval x) k - G (F x) k) by ring]
    exact (abs_add_le _ _).trans_lt (by linarith [hq (p.eval x) hpx k])

def GlobalApprox {i o : ℕ} (α : ℝ) (w d : ℕ) (F : V i → V o) : Prop :=
  Continuous F ∧ ∀ K : Set (V i), IsCompact K → ApproxOn α w d K F

theorem GlobalApprox.comp {i j o w d e : ℕ} {α : ℝ} {F : V i → V j} {G : V j → V o}
    (hF : GlobalApprox α w d F) (hG : GlobalApprox α w e G) :
    GlobalApprox α w (d+e) (G ∘ F) := by
  refine ⟨hG.1.comp hF.1, fun K hK => ?_⟩
  obtain ⟨r, hr, hcompact⟩ := (hK.image hF.1).exists_isCompact_cthickening
  apply (hF.2 K hK).comp (hG.2 _ hcompact) hcompact hG.1.continuousOn
  refine ⟨r, hr, fun x hx z hz => ?_⟩
  exact Metric.mem_cthickening_of_dist_le z (F x) r _ ⟨x, hx, rfl⟩ (le_of_lt hz)

def pairRead {m : ℕ} (i j : Fin m) (x : V m) : V 2 := vec2 (x i) (x j)
def pairWrite {m : ℕ} (i j : Fin m) (x : V m) (v : V 2) : V m :=
  fun k => if k = i then v 0 else if k = j then v 1 else x k

@[simp] theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl
@[simp] theorem pairWrite_i {m : ℕ} (i j : Fin m) (x : V m) (v : V 2) :
    pairWrite i j x v i = v 0 := by simp [pairWrite]
@[simp] theorem pairWrite_j {m : ℕ} {i j : Fin m} (hij : i ≠ j) (x : V m) (v : V 2) :
    pairWrite i j x v j = v 1 := by simp [pairWrite, Ne.symm hij]
theorem pairWrite_other {m : ℕ} {i j k : Fin m} (hi : k ≠ i) (hj : k ≠ j) (x : V m) (v : V 2) :
    pairWrite i j x v k = x k := by simp [pairWrite, hi, hj]

theorem pairRead_write {m : ℕ} {i j : Fin m} (hij : i ≠ j) (x : V m) (v : V 2) :
    pairRead i j (pairWrite i j x v) = v := by
  funext k
  fin_cases k <;> simp [pairRead, hij]

def pairLinRead {m : ℕ} (i j : Fin m) : V m →ₗ[ℝ] V 2 where
  toFun := pairRead i j
  map_add' x y := by funext k; fin_cases k <;> rfl
  map_smul' c x := by funext k; fin_cases k <;> rfl

theorem continuous_pairRead {m : ℕ} (i j : Fin m) : Continuous (pairRead i j) :=
  (pairLinRead i j).continuous_of_finiteDimensional

def pairLiftLin {m : ℕ} (i j : Fin m) (A : V 2 →ₗ[ℝ] V 2) : V m →ₗ[ℝ] V m where
  toFun x := pairWrite i j x (A (pairLinRead i j x))
  map_add' x y := by
    change pairWrite i j (x+y) (A (pairLinRead i j (x+y))) = _
    rw [map_add, map_add]
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp [pairWrite, hi, hj] <;> split <;> simp_all
  map_smul' c x := by
    change pairWrite i j (c • x) (A (pairLinRead i j (c • x))) = _
    rw [map_smul, map_smul]
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp [pairWrite, hi, hj] <;> split <;> simp_all

def pairLiftAff {m : ℕ} (i j : Fin m) (A : Aff 2 2) : Aff m m where
  toFun x := pairWrite i j x (A (pairLinRead i j x))
  linear := pairLiftLin i j A.linear
  map_vadd' p v := by
    change pairWrite i j (v+p) (A (pairLinRead i j (v+p))) = _
    rw [map_add]
    have hh := A.map_vadd (pairLinRead i j p) (pairLinRead i j v)
    change A (pairLinRead i j v + pairLinRead i j p) = _ at hh
    rw [hh]
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp [pairWrite, hi, hj, pairLiftLin] <;> split <;> simp_all

theorem liftAff_apply {m : ℕ} (i j : Fin m) (A : Aff 2 2) (x : V m) :
    pairLiftAff i j A x = pairWrite i j x (A (pairRead i j x)) := rfl

end CW4

namespace CW4
open Set

theorem rho_nonneg {α x : ℝ} (hα : α ≤ 1) (hx : 0 ≤ x) : rho α x = x := by
  unfold rho
  exact max_eq_left (by nlinarith)

theorem liftNet_pos {m : ℕ} {i j : Fin m} (hij : i ≠ j) {α : ℝ} (hα : α ≤ 1)
    (n : Net α 2 2) (hn : ExactWidth 2 n) :
    ∃ q : Net α m m, ExactWidth m q ∧ q.depth = n.depth ∧
      ∀ x : V m, (∀ k, k ≠ i → k ≠ j → 0 ≤ x k) →
        q.eval x = pairWrite i j x (n.eval (pairRead i j x)) := by
  generalize hd : n.depth = d
  induction d using Nat.strong_induction_on generalizing n with
  | h d ih =>
    cases n with
    | out A =>
      exact ⟨Net.out (pairLiftAff i j A), by simp [ExactWidth, Net.widths],
        by simpa [Net.depth, Net.widths] using hd, fun x _ => rfl⟩
    | layer A tail =>
      rename_i h
      have hh : h = 2 := hn h (by simp [Net.widths])
      subst h
      have ht : ExactWidth 2 tail := fun k hk => hn k (by simp [Net.widths, hk])
      have hlt : tail.depth < d := by
        simp [Net.depth, Net.widths] at hd ⊢
        omega
      obtain ⟨q, hqw, hqd, hq⟩ := ih tail.depth hlt tail ht rfl
      refine ⟨Net.layer (pairLiftAff i j A) q, ?_, ?_, fun x hx => ?_⟩
      · intro k hk
        simp [Net.widths] at hk
        exact hk.elim id (hqw k)
      · simp [Net.depth, Net.widths] at hd hqd ⊢
        omega
      · let z := act α (pairLiftAff i j A x)
        have hz : ∀ k, k ≠ i → k ≠ j → z k = x k := by
          intro k hi hj
          change rho α (pairLiftAff i j A x k) = x k
          rw [liftAff_apply, pairWrite_other hi hj, rho_nonneg hα (hx k hi hj)]
        have hr : pairRead i j z = act α (A (pairRead i j x)) := by
          funext k
          fin_cases k
          · simp [z, pairRead, act, liftAff_apply]
          · simp [z, pairRead, act, liftAff_apply, hij]
        change q.eval z = _
        rw [hq z (fun k hi hj => by rw [hz k hi hj]; exact hx k hi hj), hr]
        funext k
        by_cases hi : k = i <;> by_cases hj : k = j <;>
          simp [pairWrite, hi, hj, Net.eval, hz, hj]

def extraShift {m : ℕ} (i j : Fin m) (B : ℝ) : Aff m m where
  toFun x := fun k => if k = i ∨ k = j then x k else x k + B
  linear := LinearMap.id
  map_vadd' p v := by
    funext k
    by_cases hk : k = i ∨ k = j <;> simp [hk] <;> ring

theorem ApproxOn.liftPair {m D : ℕ} {α : ℝ} {i j : Fin m} {K : Set (V m)} {F : V 2 → V 2}
    (hij : i ≠ j) (hα : 0 < α) (hα' : α < 1) (hK : IsCompact K)
    (h : ApproxOn α 2 D (pairRead i j '' K) F) :
    ApproxOn α m D K (fun x => pairWrite i j x (F (pairRead i j x))) := by
  intro ε hε
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨n, hn, hnd, herr⟩ := h ε hε
  obtain ⟨q, hqw, hqd, hq⟩ := liftNet_pos hij hα'.le n hn
  let p := (q.pre (extraShift i j B)).thenNet (Net.out (extraShift i j (-B)))
  refine ⟨p, ?_, ?_, fun x hx k => ?_⟩
  · intro d hd
    simp [p, Net.widths] at hd
    exact hqw d hd
  · have hpdepth : p.depth = q.depth := by simp [p, Net.depth, Net.widths]
    rw [hpdepth, hqd]; exact hnd
  · let z := extraShift i j B x
    have hz : ∀ l, l ≠ i → l ≠ j → 0 ≤ z l := by
      intro l hi hj
      have hh := norm_le_pi_norm x l
      rw [Real.norm_eq_abs] at hh
      have hxb := hB x hx
      have hneg := neg_abs_le (x l)
      change 0 ≤ if l = i ∨ l = j then x l else x l+B
      simp [hi, hj]
      linarith
    have hread : pairRead i j z = pairRead i j x := by
      funext l
      fin_cases l <;> simp [pairRead, z, extraShift]
    have he := herr (pairRead i j x) ⟨x, hx, rfl⟩
    change |p.eval x k - pairWrite i j x (F (pairRead i j x)) k| < ε
    simp only [p, Net.eval_thenNet, Net.eval_pre, Net.eval]
    change |extraShift i j (-B) (q.eval z) k - _| < ε
    rw [hq z hz, hread]
    by_cases hi : k = i
    · subst k
      simpa [extraShift, pairWrite] using he 0
    · by_cases hj : k = j
      · subst k
        simpa [extraShift, pairWrite, Ne.symm hij] using he 1
      · simp [extraShift, pairWrite, hi, hj, z, hε]

end CW4

namespace CW4
open Set

theorem GlobalApprox.pairLift {m D : ℕ} {α : ℝ} {i j : Fin m} {F : V 2 → V 2}
    (hij : i ≠ j) (hα : 0 < α) (hα' : α < 1) (h : GlobalApprox α 2 D F) :
    GlobalApprox α m D (fun x => pairWrite i j x (F (pairRead i j x))) := by
  refine ⟨?_, fun K hK => ?_⟩
  · apply continuous_pi
    intro k
    by_cases hi : k = i
    · simp only [pairWrite, if_pos hi]
      exact (continuous_apply (0 : Fin 2)).comp (h.1.comp (continuous_pairRead i j))
    · by_cases hj : k = j
      · simp only [pairWrite, if_neg hi, if_pos hj]
        exact (continuous_apply (1 : Fin 2)).comp (h.1.comp (continuous_pairRead i j))
      · simp only [pairWrite, if_neg hi, if_neg hj]
        exact continuous_apply k
  · exact ApproxOn.liftPair hij hα hα' hK (h.2 _ (hK.image (continuous_pairRead i j)))

end CW4
