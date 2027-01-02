import CW4.CompImage
import CW4.Hinge

/-! Straight-line register synthesis. An Addable expression may use dirty
    registers not in its declared support; only the target changes in the
    limiting shear. The input traces can themselves vary arbitrarily. -/
noncomputable section
namespace CW4.Upper
open Set Metric

abbrev State (m : ℕ) := ℝ → V m

def plus {m} (X : State m) (j : Fin m) (u : ℝ→ℝ) : State m :=
  fun t i => if i=j then X t i+u t else X t i

def diagAff {m} (a b : V m) : Aff m m where
  toFun x := fun i => a i*x i+b i
  linear := {
    toFun := fun x i => a i*x i
    map_add' := by intro x y; funext i; simp; ring
    map_smul' := by intro s x; funext i; simp; ring }
  map_vadd' p v := by funext i; simp; ring

def scale {m} (X : State m) (j : Fin m) (a : ℝ) : State m :=
  fun t i => if i=j then a*X t i else X t i

theorem continuousOn_plus {m} {X : State m} (hX : ContinuousOn X seg)
    (j : Fin m) {u : ℝ→ℝ} (hu : ContinuousOn u seg) : ContinuousOn (plus X j u) seg := by
  apply continuousOn_pi.mpr; intro i
  by_cases h : i=j
  · simp only [plus, if_pos h]
    exact ((continuous_apply i).comp_continuousOn hX).add hu
  · simp only [plus,if_neg h]
    exact (continuous_apply i).comp_continuousOn hX

theorem continuousOn_scale {m} {X : State m} (hX : ContinuousOn X seg)
    (j : Fin m) (a : ℝ) : ContinuousOn (scale X j a) seg := by
  apply continuousOn_pi.mpr; intro i
  by_cases h : i=j
  · simp only [scale,if_pos h]
    exact continuousOn_const.mul ((continuous_apply i).comp_continuousOn hX)
  · simp only [scale,if_neg h]
    exact (continuous_apply i).comp_continuousOn hX

theorem track_scale {m} (α : ℝ) (X : State m) (j : Fin m) (a : ℝ) :
    Tracks α m 0 seg X (scale X j a) := by
  convert Tracks.affine X (diagAff (fun i => if i=j then a else 1) 0) using 1
  funext t i; by_cases h : i=j <;> simp [Function.comp_apply,scale,diagAff,h]

theorem track_const {m} (α : ℝ) (X : State m) (j : Fin m) (a : ℝ) :
    Tracks α m 0 seg X (plus X j (fun _ => a)) := by
  convert Tracks.affine X (diagAff 1 (fun i => if i=j then a else 0)) using 1
  funext t i; by_cases h : i=j <;> simp [Function.comp_apply,plus,diagAff,h]

theorem tracks_chain {i j o w d e} {α} {X : State i} {Y : State j} {Z : State o}
    (hX : Tracks α w d seg X Y) (hY : ContinuousOn Y seg) (hZ : Tracks α w e seg Y Z) :
    Tracks α w (d+e) seg X Z :=
  hX.comp ((isCompact_Icc : IsCompact seg).image_of_continuousOn hY) hZ

theorem cont_of_shear {α d g} (hg : GlobalApprox α 2 d (planeShear g)) : Continuous g := by
  have h : Continuous (fun x : ℝ => vec2 x 0) := by
    apply continuous_pi; intro i; fin_cases i <;> simp [vec2] <;> fun_prop
  have h' := (continuous_apply (1:Fin 2)).comp (hg.1.comp h)
  simpa [Function.comp_def] using h'

def Unary (α : ℝ) (D : ℕ) (A : Set ℝ) (g : ℝ→ℝ) : Prop :=
  ContinuousOn g A ∧ ∀ K : Set (V 2), IsCompact K → (∀ z∈K,z 0∈A) →
    ApproxOn α 2 D K (planeShear g)

theorem unary_global {α D g} (h : GlobalApprox α 2 D (planeShear g)) :
    Unary α D univ g := ⟨(cont_of_shear h).continuousOn, fun K hK _ => h.2 K hK⟩

theorem track_unary_one {m D α A g} {X : State m} (hα : 0<α) (hα' : α<1)
    (i j : Fin m) (hij : i≠j) (hX : ContinuousOn X seg)
    (hi : ∀ t∈seg, X t i∈A) (h : Unary α D A g) :
    Tracks α m D seg X (plus X j (fun t => g (X t i))) := by
  let K := X '' seg
  have hK : IsCompact K := (isCompact_Icc : IsCompact seg).image_of_continuousOn hX
  have hR := h.2 (pairRead i j '' K) (hK.image (continuous_pairRead i j))
    (by rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩; exact hi t ht)
  have hL := ApproxOn.liftPair hij hα hα' hK hR
  apply hL.tracks.congr (eqOn_refl _ _)
  intro t ht; funext l
  by_cases ha : l=i <;> by_cases hb : l=j <;>
    simp [Function.comp_apply,plus,pairWrite,pairRead,ha,hb] <;> simp_all

theorem track_unary {m D α A g} {X : State m} (hα : 0<α) (hα' : α<1)
    (i j : Fin m) (hij : i≠j) (hX : ContinuousOn X seg)
    (hi : ∀ t∈seg, X t i∈A) (h : Unary α D A g) (c : ℝ) :
    Tracks α m D seg X (plus X j (fun t => c*g (X t i))) := by
  by_cases hc : c=0
  · subst c; simpa using (track_const α X j 0).mono_depth (Nat.zero_le D)
  let U := scale X j c⁻¹
  have hU := continuousOn_scale hX j c⁻¹
  have hui (t : ℝ) : U t i = X t i := by simp [U,scale,hij]
  have h₂ := track_unary_one hα hα' i j hij hU (by intro t ht; simpa [scale,hij] using hi t ht) h
  have huc := continuousOn_plus hU j (h.1.comp ((continuous_apply i).comp_continuousOn hU)
    (fun t ht => by simpa [Function.comp_apply,scale,hij] using hi t ht))
  have h' := tracks_chain (tracks_chain (track_scale α X j c⁻¹) hU h₂) huc
    (track_scale α _ j c)
  simp only [zero_add,add_zero] at h'
  apply h'.congr (eqOn_refl _ _)
  intro t ht; funext l
  by_cases hl : l=j
  · subst l; simp [U,scale,plus,hij,hc]; field_simp
  · simp [U,scale,plus,hl]

/-- An expression, with read-only coordinates S. run is universal in the
    other coordinates and in the coefficient, so restoration is composable. -/
structure Addable {m : ℕ} (α : ℝ) (D : ℕ) (S : Set (Fin m)) (R : State m) (g : ℝ→ℝ) : Prop where
  cont : ContinuousOn g seg
  run : ∀ (j : Fin m), j∉S → ∀ (c : ℝ) (X : State m), ContinuousOn X seg →
    (∀ t,∀ k∈S, X t k=R t k) → Tracks α m D seg X (plus X j (fun t => c*g t))

theorem addable_const {m α S} (R : State m) (b : ℝ) : Addable α 0 S R (fun _=>b) :=
  ⟨continuousOn_const,fun j _ c X _ _ => track_const α X j (c*b)⟩

theorem addable_unary {m α D S A g} {R : State m} (hα : 0<α) (hα' : α<1)
    (i : Fin m) (hi : i∈S) (hRi : ContinuousOn (fun t => R t i) seg)
    (hRange : ∀ t∈seg, R t i∈A) (h : Unary α D A g) :
    Addable α D S R (fun t => g (R t i)) := by
  refine ⟨h.1.comp hRi hRange,fun j hj c X hX hr => ?_⟩
  have hij : i ≠ j := fun he => hj (he ▸ hi)
  have he (t : ℝ) : X t i = R t i := hr t i hi
  simpa only [he] using track_unary hα hα' i j hij hX (fun t ht=>he t ▸ hRange t ht) h c

theorem Addable.smul {m α D S R g} (u : Addable (m:=m) α D S R g) (a : ℝ) :
    Addable α D S R (fun t => a*g t) := by
  refine ⟨continuousOn_const.mul u.cont,fun j hj c X hX hr => ?_⟩
  simpa only [mul_assoc] using u.run j hj (c*a) X hX hr

theorem Addable.add {m α D E S R f g} (u : Addable (m:=m) α D S R f)
    (v : Addable α E S R g) : Addable α (D+E) S R (fun t => f t+g t) := by
  refine ⟨u.cont.add v.cont,fun j hj c X hX hr => ?_⟩
  let Y := plus X j (fun t=>c*f t)
  have hY : ContinuousOn Y seg := continuousOn_plus hX j (continuousOn_const.mul u.cont)
  have h := tracks_chain (u.run j hj c X hX hr) hY (v.run j hj c Y hY
    (fun t k hk => by simp [Y,plus,ne_of_mem_of_not_mem hk hj,hr t k hk]))
  apply h.congr (eqOn_refl _ _)
  intro t ht; funext k
  by_cases hkj : k=j <;> simp [plus,Y,hkj] <;> ring

theorem Addable.sub {m α D E S R f g} (u : Addable (m:=m) α D S R f)
    (v : Addable α E S R g) : Addable α (D+E) S R (fun t => f t-g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using u.add (v.smul (-1))

end CW4.Upper

namespace CW4.Upper
open Set Metric
noncomputable section

/-- Uniformly small dirty-register contamination on a compact family. -/
theorem small_drift {f w H : ℝ → ℝ} (hf : ContinuousOn f seg) (hw : ContinuousOn w seg)
    (hH : Continuous H) (ε : ℝ) (hε : 0<ε) :
    ∃ δ > 0, ∀ t∈seg, |H (δ*w t+f t)-H (f t)|<ε := by
  have hs : IsCompact seg := isCompact_Icc
  obtain ⟨B,hB⟩ := (hs.image_of_continuousOn hw).isBounded.exists_norm_le
  obtain ⟨r, hr, hC⟩ := (hs.image_of_continuousOn hf).exists_isCompact_cthickening
  obtain ⟨s, hS, hu⟩ := uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous hH.continuousOn) ε hε
  let δ := min r s / (|B|+1)
  have hδ : 0<δ := div_pos (lt_min hr hS) (by positivity)
  refine ⟨δ,hδ,fun t ht => ?_⟩
  have hwB : |w t| ≤ B := by simpa [Real.norm_eq_abs] using hB (w t) ⟨t,ht,rfl⟩
  have hd : dist (δ*w t+f t) (f t) < min r s := by
    rw [Real.dist_eq,add_sub_cancel_right,abs_mul,abs_of_pos hδ]
    calc
      δ*|w t| < δ*(|B|+1) := mul_lt_mul_of_pos_left (by linarith [le_abs_self B]) hδ
      _ = _ := by dsimp [δ]; field_simp
  have hft : f t ∈ f '' seg := ⟨t,ht,rfl⟩
  have hx := mem_cthickening_of_dist_le (δ*w t+f t) (f t) r _ hft
    (hd.le.trans (min_le_left _ _))
  have hy := mem_cthickening_of_dist_le (f t) (f t) r _ hft (by simpa using hr.le)
  exact hu _ hx _ hy (hd.trans_le (min_le_right _ _))

/-- Register borrowing is valid on arbitrary compact input traces and
    arbitrary old contents. All synthesized programs retain one depth budget
    as the scratch coefficient goes to zero. -/
theorem Addable.borrow {m α D E S R f g} (u : Addable (m:=m) α D S R f)
    (hα : 0<α) (hα' : α<1) (hg : GlobalApprox α 2 E (planeShear g))
    (spare : ∀ j∉S, ∃ k∉S, k≠j) :
    Addable α (2*D+E) S R (fun t => g (f t)) := by
  have hg' := cont_of_shear hg
  refine ⟨hg'.comp_continuousOn u.cont,fun j hj c X hX hr => Tracks.limit ?_⟩
  intro ε hε
  obtain ⟨k,hk,hkj⟩ := spare j hj
  obtain ⟨δ,hδ,herr⟩ := small_drift (H:=fun s=>c*g s) u.cont
    ((continuous_apply k).comp_continuousOn hX) (continuous_const.mul hg') ε hε
  let W := scale X k δ
  let Z := plus W k (fun t=>1*f t)
  let G := plus Z j (fun t=>c*g (Z t k))
  let Q := plus G k (fun t=>(-1)*f t)
  let F := scale Q k δ⁻¹
  have hW : ContinuousOn W seg := continuousOn_scale hX _ _
  have hZ : ContinuousOn Z seg := continuousOn_plus hW k (continuousOn_const.mul u.cont)
  have hG : ContinuousOn G seg := continuousOn_plus hZ j
    (continuousOn_const.mul (hg'.comp_continuousOn ((continuous_apply k).comp_continuousOn hZ)))
  have hQ : ContinuousOn Q seg := continuousOn_plus hG k (continuousOn_const.mul u.cont)
  have Wok (t l) (hl : l∈S) : W t l=R t l := by
    simp [W,scale,ne_of_mem_of_not_mem hl hk,hr t l hl]
  have Gok (t l) (hl : l∈S) : G t l=R t l := by
    simp [G,Z,W,plus,scale,ne_of_mem_of_not_mem hl hj,ne_of_mem_of_not_mem hl hk,hr t l hl]
  have h₁ : Tracks α m D seg X Z := by
    simpa only [zero_add] using tracks_chain (track_scale α X k δ) hW (u.run k hk 1 W hW Wok)
  have h₂ := tracks_chain h₁ hZ (track_unary hα hα' k j hkj hZ
    (fun _ _ => mem_univ _) (unary_global hg) c)
  have h₃ := tracks_chain h₂ hG (u.run k hk (-1) G hG Gok)
  have h₄ := tracks_chain h₃ hQ (track_scale α Q k δ⁻¹)
  refine ⟨F,h₄.mono_depth (by omega),fun t ht l => ?_⟩
  have Ztk : Z t k=δ*X t k+f t := by simp [Z,W,plus,scale]
  by_cases hjl : l=j
  · subst l
    have hE := herr t ht
    simpa [F,Q,G,Ztk,Z,W,plus,scale,Ne.symm hkj,hkj] using
      (show |X t j + c*g (δ*X t k+f t) - (X t j+c*g (f t))|<ε by simpa using hE)
  · by_cases hkl : l=k
    · subst l
      have heq : (δ⁻¹*(δ*X t k+f t+-f t))=X t k := by
        rw [add_neg_cancel_right,inv_mul_cancel_left₀ hδ.ne']
      simpa [F,Q,G,Z,W,plus,scale,hkj,hjl,inv_mul_cancel_left₀ hδ.ne'] using hε
    · simp [F,Q,G,Z,W,plus,scale,hjl,hkl,hε]

end
end CW4.Upper
