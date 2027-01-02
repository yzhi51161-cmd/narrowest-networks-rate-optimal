import CW4.EncodeNet

/-! Width three suffices to compute two scalar outputs, retaining one input
    coordinate. The outer-network-first composition lemma handles the
    closed input strip, so the scalar premise need not extend past [0,1]. -/
noncomputable section
namespace CW4
open Set

def UpperStatementTwo : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
    ∀ f : Fin 2 → ℝ → ℝ, (∀ j, UnitC2 (f j)) → ∀ L : ℕ, 1 ≤ L →
      ∃ n : Net α 1 2, ExactWidth 3 n ∧ n.depth ≤ L ∧
        ∀ t ∈ seg, ∀ j, |n.eval (vec1 t) j - f j t| ≤ C / (L:ℝ)^4

private theorem two_trace {α : ℝ} {n : ℕ} (hα : 0 < α) (hα' : α < 1)
    (p : Fin 2 → ℝ → ℝ) (hp : ∀ j, Upper.Unary α n seg (p j)) :
    Tracks α 3 (2*n) seg vec1 (fun t j => p j t) := by
  let X : Upper.State 3 := fun t => ![t,0,0]
  let Y := Upper.plus X (1 : Fin 3) (p 0)
  let Z := Upper.plus Y (2 : Fin 3) (p 1)
  have hX : ContinuousOn X seg := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact continuousOn_id
    · exact continuousOn_const
    · exact continuousOn_const
  have hY : ContinuousOn Y seg := Upper.continuousOn_plus hX 1 (hp 0).1
  have hZ : ContinuousOn Z seg := Upper.continuousOn_plus hY 2 (hp 1).1
  have hX0 (t : ℝ) : X t 0 = t := rfl
  have hY0 (t : ℝ) : Y t 0 = t := by
    simp [Y, Upper.plus, show (0 : Fin 3) ≠ 1 by decide, hX0]
  have hinit : Tracks α 3 0 seg vec1 X := by
    apply (Tracks.affine (α:=α) (w:=3) vec1 (Upper.initAff (0 : Fin 3))).congr (eqOn_refl _ _)
    intro t ht
    funext i
    fin_cases i <;> simp [Function.comp_apply, Upper.initAff, vec1, X]
  have hfirst : Tracks α 3 n seg X Y := by
    simpa only [Y, hX0] using
      Upper.track_unary_one hα hα' (0 : Fin 3) (1 : Fin 3) (by decide) hX
        (fun t ht => (hX0 t).symm ▸ ht) (hp 0)
  have hsecond : Tracks α 3 n seg Y Z := by
    simpa only [Z, hY0] using
      Upper.track_unary_one hα hα' (0 : Fin 3) (2 : Fin 3) (by decide) hY
        (fun t ht => (hY0 t).symm ▸ ht) (hp 1)
  let A : Aff 3 2 := (pairLinRead (1 : Fin 3) (2 : Fin 3)).toAffineMap
  have h := Upper.tracks_chain
    (Upper.tracks_chain (Upper.tracks_chain hinit hX hfirst) hY hsecond)
    hZ (Tracks.affine (α:=α) (w:=3) Z A)
  have h' : Tracks α 3 (2*n) seg vec1 (A ∘ Z) := h.mono_depth (by omega)
  apply h'.congr (eqOn_refl _ _)
  intro t ht
  funext j
  fin_cases j <;> simp [Function.comp_apply, A, pairLinRead, pairRead, Z, Y, X, Upper.plus]

/-- (A2) conditional on the scalar planar premise. -/
theorem upper_two (P : PlanarPremise) : UpperStatementTwo := by
  obtain ⟨C, hC, hP⟩ := P
  let C' : ℝ := 256*(C+1)
  refine ⟨C', by dsimp [C']; positivity, fun α hα hα' f hf L hL => ?_⟩
  by_cases hshort : L < 2
  · have hL1 : L = 1 := by omega
    subst L
    refine ⟨Net.out (AffineMap.const ℝ (V 1) (0 : V 2)),
      by simp [ExactWidth, Net.widths], by simp [Net.depth, Net.widths], ?_⟩
    intro t ht j
    obtain ⟨d,e,he,hd⟩ := hf j
    have hb := (hd t ht).2.2.1
    have hbig : (1 : ℝ) ≤ C' := by dsimp [C']; linarith
    simpa [Net.eval, abs_neg] using hb.trans hbig
  · let n := L/2
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    choose p hs he hp using fun j => hP α hα hα' (f j) (hf j) n hn
    have hu (j : Fin 2) : Upper.Unary α n seg (p j) := ⟨(hs j).1,hp j⟩
    obtain ⟨net,hw,hd,hnet⟩ := two_trace hα hα' p hu (1/(n:ℝ)^4) (by positivity)
    refine ⟨net,hw,hd.trans (by dsimp [n]; omega),fun t ht j => ?_⟩
    have hbound : (L:ℝ) ≤ 4*(n:ℝ) := by
      exact_mod_cast (show L ≤ 4*n by dsimp [n]; omega)
    have hpows := pow_le_pow_left₀ hLpos.le hbound 4
    have herr : |net.eval (vec1 t) j - f j t| ≤ (C+1)/(n:ℝ)^4 := by
      have htri := abs_add_le (net.eval (vec1 t) j - p j t) (p j t - f j t)
      rw [sub_add_sub_cancel] at htri
      have hi := hnet t ht j
      have hf' := he j t ht
      rw [add_div] 
      linarith
    apply herr.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      (C+1)*(L:ℝ)^4 ≤ (C+1)*(4*(n:ℝ))^4 :=
        mul_le_mul_of_nonneg_left hpows (by positivity)
      _ = C'*(n:ℝ)^4 := by dsimp [C']; ring

theorem A2 (P : PlanarPremise) : UpperStatementTwo := upper_two P

#print axioms CW4.A2
end CW4
