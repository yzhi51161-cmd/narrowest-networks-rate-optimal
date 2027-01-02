import CW4.Registers
import CW4.Periodic
import CW4.ProfilesNet

/-! Straight-line register synthesis. An Addable expression may use dirty
    registers not in its declared support; only the target changes in the
    limiting shear. The input traces can themselves vary arbitrarily. -/
noncomputable section
namespace CW4.CompactTrace
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
local notation "domain" => (Set.univ : Set T)
open Set Metric

abbrev State (T : Type*) (m : ℕ) := T → V m

def plus {m} (X : State T m) (j : Fin m) (u : T→ℝ) : State T m :=
  fun t i => if i=j then X t i+u t else X t i

def scale {m} (X : State T m) (j : Fin m) (a : ℝ) : State T m :=
  fun t i => if i=j then a*X t i else X t i

theorem continuousOn_plus {m} {X : State T m} (hX : ContinuousOn X domain)
    (j : Fin m) {u : T→ℝ} (hu : ContinuousOn u domain) : ContinuousOn (plus X j u) domain := by
  apply continuousOn_pi.mpr; intro i
  by_cases h : i=j
  · simp only [plus, if_pos h]
    exact ((continuous_apply i).comp_continuousOn hX).add hu
  · simp only [plus,if_neg h]
    exact (continuous_apply i).comp_continuousOn hX

theorem continuousOn_scale {m} {X : State T m} (hX : ContinuousOn X domain)
    (j : Fin m) (a : ℝ) : ContinuousOn (scale X j a) domain := by
  apply continuousOn_pi.mpr; intro i
  by_cases h : i=j
  · simp only [scale,if_pos h]
    exact continuousOn_const.mul ((continuous_apply i).comp_continuousOn hX)
  · simp only [scale,if_neg h]
    exact (continuous_apply i).comp_continuousOn hX

theorem track_scale {m} (α : ℝ) (X : State T m) (j : Fin m) (a : ℝ) :
    Tracks α m 0 domain X (scale X j a) := by
  convert Tracks.affine X (CW4.Upper.diagAff (fun i => if i=j then a else 1) 0) using 1
  funext t i; by_cases h : i=j <;> simp [Function.comp_apply,scale,CW4.Upper.diagAff,h]

theorem track_const {m} (α : ℝ) (X : State T m) (j : Fin m) (a : ℝ) :
    Tracks α m 0 domain X (plus X j (fun _ => a)) := by
  convert Tracks.affine X (CW4.Upper.diagAff 1 (fun i => if i=j then a else 0)) using 1
  funext t i; by_cases h : i=j <;> simp [Function.comp_apply,plus,CW4.Upper.diagAff,h]

theorem tracks_chain {i j o w d e} {α} {X : State T i} {Y : State T j} {Z : State T o}
    (hX : Tracks α w d domain X Y) (hY : ContinuousOn Y domain) (hZ : Tracks α w e domain Y Z) :
    Tracks α w (d+e) domain X Z :=
  hX.comp ((isCompact_univ : IsCompact domain).image_of_continuousOn hY) hZ

theorem track_unary_one {m D α A g} {X : State T m} (hα : 0<α) (hα' : α<1)
    (i j : Fin m) (hij : i≠j) (hX : ContinuousOn X domain)
    (hi : ∀ t∈domain, X t i∈A) (h : CW4.Upper.Unary α D A g) :
    Tracks α m D domain X (plus X j (fun t => g (X t i))) := by
  let K := X '' domain
  have hK : IsCompact K := (isCompact_univ : IsCompact domain).image_of_continuousOn hX
  have hR := h.2 (pairRead i j '' K) (hK.image (continuous_pairRead i j))
    (by rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩; exact hi t ht)
  have hL := ApproxOn.liftPair hij hα hα' hK hR
  apply hL.tracks.congr (eqOn_refl _ _)
  intro t ht; funext l
  by_cases ha : l=i <;> by_cases hb : l=j <;>
    simp [Function.comp_apply,plus,pairWrite,pairRead,ha,hb] <;> simp_all

theorem track_unary {m D α A g} {X : State T m} (hα : 0<α) (hα' : α<1)
    (i j : Fin m) (hij : i≠j) (hX : ContinuousOn X domain)
    (hi : ∀ t∈domain, X t i∈A) (h : CW4.Upper.Unary α D A g) (c : ℝ) :
    Tracks α m D domain X (plus X j (fun t => c*g (X t i))) := by
  by_cases hc : c=0
  · subst c; simpa using (track_const α X j 0).mono_depth (Nat.zero_le D)
  let U := scale X j c⁻¹
  have hU := continuousOn_scale hX j c⁻¹
  have hui (t : T) : U t i = X t i := by simp [U,scale,hij]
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
structure Addable {m : ℕ} (α : ℝ) (D : ℕ) (S : Set (Fin m)) (R : State T m) (g : T→ℝ) : Prop where
  cont : ContinuousOn g domain
  run : ∀ (j : Fin m), j∉S → ∀ (c : ℝ) (X : State T m), ContinuousOn X domain →
    (∀ t,∀ k∈S, X t k=R t k) → Tracks α m D domain X (plus X j (fun t => c*g t))

end CW4.CompactTrace

namespace CW4.CompactTrace
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
local notation "domain" => (Set.univ : Set T)
open Set Metric
noncomputable section

/-- Uniformly small dirty-register contamination on a compact family. -/
theorem small_drift {f w : T → ℝ} {H : ℝ → ℝ} (hf : ContinuousOn f domain) (hw : ContinuousOn w domain)
    (hH : Continuous H) (ε : ℝ) (hε : 0<ε) :
    ∃ δ > 0, ∀ t∈domain, |H (δ*w t+f t)-H (f t)|<ε := by
  have hs : IsCompact domain := isCompact_univ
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
  have hft : f t ∈ f '' domain := ⟨t,ht,rfl⟩
  have hx := mem_cthickening_of_dist_le (δ*w t+f t) (f t) r _ hft
    (hd.le.trans (min_le_left _ _))
  have hy := mem_cthickening_of_dist_le (f t) (f t) r _ hft (by simpa using hr.le)
  exact hu _ hx _ hy (hd.trans_le (min_le_right _ _))

/-- Register borrowing is valid on arbitrary compact input traces and
    arbitrary old contents. All synthesized programs retain one depth budget
    as the scratch coefficient goes to zero. -/
theorem Addable.borrow {m α D E S R f g} (u : Addable (T:=T) (m:=m) α D S R f)
    (hα : 0<α) (hα' : α<1) (hg : GlobalApprox α 2 E (planeShear g))
    (spare : ∀ j∉S, ∃ k∉S, k≠j) :
    Addable α (2*D+E) S R (fun t => g (f t)) := by
  have hg' := CW4.Upper.cont_of_shear hg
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
  have hW : ContinuousOn W domain := continuousOn_scale hX _ _
  have hZ : ContinuousOn Z domain := continuousOn_plus hW k (continuousOn_const.mul u.cont)
  have hG : ContinuousOn G domain := continuousOn_plus hZ j
    (continuousOn_const.mul (hg'.comp_continuousOn ((continuous_apply k).comp_continuousOn hZ)))
  have hQ : ContinuousOn Q domain := continuousOn_plus hG k (continuousOn_const.mul u.cont)
  have Wok (t l) (hl : l∈S) : W t l=R t l := by
    simp [W,scale,ne_of_mem_of_not_mem hl hk,hr t l hl]
  have Gok (t l) (hl : l∈S) : G t l=R t l := by
    simp [G,Z,W,plus,scale,ne_of_mem_of_not_mem hl hj,ne_of_mem_of_not_mem hl hk,hr t l hl]
  have h₁ : Tracks α m D domain X Z := by
    simpa only [zero_add] using tracks_chain (track_scale α X k δ) hW (u.run k hk 1 W hW Wok)
  have h₂ := tracks_chain h₁ hZ (track_unary hα hα' k j hkj hZ
    (fun _ _ => mem_univ _) (CW4.Upper.unary_global hg) c)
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
end CW4.CompactTrace

noncomputable section
namespace CW4
open Set
/-- Add a function of the control registers on an entire admissible domain.
    The non-control coordinates are free; no parametrized target curve enters
    this statement. Ω is allowed to be a closed strip, for example. -/
structure WholeAddable {m : ℕ} (α : ℝ) (D : ℕ) (S : Set (Fin m))
    (Ω : Set (V m)) (f : V m → ℝ) : Prop where
  cont : ContinuousOn f Ω
  controls : ∀ x z, (∀ i∈S, x i=z i) → f x=f z
  run : ∀ j∉S, ∀ c : ℝ, ∀ K : Set (V m), IsCompact K → K ⊆ Ω →
    ApproxOn α m D K (fun x i => if i=j then x i+c*f x else x i)

/-- **Whole-compact dirty-register lemma.** For every compact K inside the
    allowed control domain, the same physical width-m network approximates
    the composite shear uniformly over ALL inputs in K (including the old
    values of the scratch and output). The output predicate is exactly the
    input predicate used on the next borrow, so the statement iterates. -/
theorem WholeAddable.borrow {m D E : ℕ} {α : ℝ} {S : Set (Fin m)}
    {Ω : Set (V m)} {f : V m → ℝ} {g : ℝ → ℝ}
    (h : WholeAddable α D S Ω f) (hα : 0<α) (hα' : α<1)
    (hg : GlobalApprox α 2 E (planeShear g))
    (hΩ : ∀ x∈Ω, ∀ z, (∀ i∈S, z i=x i) → z∈Ω)
    (spare : ∀ j∉S, ∃ k∉S, k≠j) :
    WholeAddable α (2*D+E) S Ω (g ∘ f) := by
  refine ⟨(Upper.cont_of_shear hg).comp_continuousOn h.cont,
    fun x z hxz => congrArg g (h.controls x z hxz), fun j hj c K hK hKΩ => ?_⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R : K → V m := Subtype.val
  have hR : Continuous R := continuous_subtype_val
  have hu : CompactTrace.Addable α D S R (fun t => f (R t)) := by
    refine ⟨h.cont.comp hR.continuousOn (fun t _ => hKΩ t.property),
      fun y hy a X hX hXR => ?_⟩
    let J := X '' (univ : Set K)
    have hJ : IsCompact J := isCompact_univ.image_of_continuousOn hX
    have hsub : J ⊆ Ω := by
      rintro z ⟨t,ht,rfl⟩
      exact hΩ (R t) (hKΩ t.property) (X t) (hXR t)
    have hnet := (h.run y hy a J hJ hsub).tracks
    apply hnet.congr (eqOn_refl _ _)
    intro t ht; funext i
    simp only [Function.comp_apply, CompactTrace.plus, h.controls (X t) (R t) (hXR t)]
  have hv := (hu.borrow hα hα' hg spare).run j hj c R hR.continuousOn (fun _ _ _ => rfl)
  intro ε hε
  obtain ⟨n,hw,hd,hn⟩ := hv ε hε
  exact ⟨n,hw,hd,fun x hx => hn ⟨x,hx⟩ (mem_univ _)⟩

end CW4

noncomputable section
namespace CW4
open Set
/-- Full-domain base case. In particular take A=[0,1] and the physical
    shear supplied by (P), or A=univ and one of the periodic extensions. -/
theorem WholeAddable.ofUnary {m D : ℕ} {α : ℝ} {S : Set (Fin m)} {Ω : Set (V m)}
    {A : Set ℝ} {f : ℝ → ℝ} (hα : 0<α) (hα' : α<1) (i : Fin m) (hi : i∈S)
    (hΩ : ∀ x∈Ω, x i∈A) (h : Upper.Unary α D A f) :
    WholeAddable α D S Ω (fun x => f (x i)) := by
  refine ⟨h.1.comp (continuous_apply i).continuousOn hΩ,fun x z hxz => congrArg f (hxz i hi),
    fun j hj c K hK hKΩ => ?_⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R : K → V m := Subtype.val
  have hT := CompactTrace.track_unary (X:=R) hα hα' i j (ne_of_mem_of_not_mem hi hj)
    continuous_subtype_val.continuousOn (fun t _ => hΩ (R t) (hKΩ t.property)) h c
  intro ε hε
  obtain ⟨n,hw,hd,hn⟩ := hT ε hε
  exact ⟨n,hw,hd,fun x hx => hn ⟨x,hx⟩ (mem_univ _)⟩

/-- Full-domain addition of arbitrary previously constructed features. -/
theorem WholeAddable.add {m D E : ℕ} {α : ℝ} {S : Set (Fin m)}
    {Ω : Set (V m)} {f g : V m → ℝ} (a : WholeAddable α D S Ω f) (b : WholeAddable α E S Ω g)
    (hΩ : ∀ x∈Ω, ∀ z, (∀ i∈S, z i=x i) → z∈Ω) :
    WholeAddable α (D+E) S Ω (fun x => f x+g x) := by
  refine ⟨a.cont.add b.cont,fun x z hxz => by rw [a.controls x z hxz,b.controls x z hxz],
    fun j hj c K hK hKΩ => ?_⟩
  let F (x : V m) : V m := fun i => if i=j then x i+c*f x else x i
  have hF : ContinuousOn F K := by
    apply continuousOn_pi.mpr; intro i; by_cases h : i=j
    · simpa only [F,if_pos h] using (continuous_apply i).continuousOn.add
        (continuousOn_const.mul (a.cont.mono hKΩ))
    · simpa only [F,if_neg h] using (continuous_apply i).continuousOn
  have hf (x) (i) (hi : i∈S) : F x i=x i := by simp [F,ne_of_mem_of_not_mem hi hj]
  have hK' := hK.image_of_continuousOn hF
  have hKΩ' : F '' K ⊆ Ω := by rintro _ ⟨x,hx,rfl⟩; exact hΩ x (hKΩ hx) _ (hf x)
  have hg := ApproxOn.comp_image hK hF (a.run j hj c K hK hKΩ)
    (b.run j hj c _ hK' hKΩ')
  intro ε hε
  obtain ⟨n,hw,hd,hn⟩ := hg ε hε
  refine ⟨n,hw,hd,fun x hx i => ?_⟩
  have h := hn x hx i
  change |n.eval x i - (if i=j then F x i+c*g (F x) else F x i)| < ε at h
  have he := b.controls (F x) x (hf x)
  rw [he] at h
  by_cases h' : i=j
  · simpa only [F,if_pos h',mul_add,add_assoc] using h
  · simpa only [F,if_neg h'] using h

end CW4

noncomputable section
namespace CW4
open Set
theorem WholeAddable.smul {m D : ℕ} {α : ℝ} {S : Set (Fin m)} {Ω : Set (V m)} {f : V m→ℝ}
    (u : WholeAddable α D S Ω f) (b : ℝ) : WholeAddable α D S Ω (fun x=>b*f x) := by
  refine ⟨continuousOn_const.mul u.cont,fun x z hxz=>congrArg (b*·) (u.controls x z hxz),
    fun j hj c K hK hKΩ => ?_⟩
  simpa only [mul_assoc] using u.run j hj (c*b) K hK hKΩ

theorem WholeAddable.sub {m D E : ℕ} {α : ℝ} {S : Set (Fin m)}
    {Ω : Set (V m)} {f g : V m → ℝ} (a : WholeAddable α D S Ω f) (b : WholeAddable α E S Ω g)
    (hΩ : ∀ x∈Ω, ∀ z, (∀ i∈S, z i=x i) → z∈Ω) :
    WholeAddable α (D+E) S Ω (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using a.add (b.smul (-1)) hΩ

/-- Concrete application to the decoder's only nested borrow. The dirty
    output and scratch coordinates can range independently across ANY
    compact set in R^m, whether or not it meets the encoded target curve. -/
theorem whole_minmax {m d : ℕ} {α : ℝ} (hα : 0<α) (hα' : α<1)
    (i j k y : Fin m) (hij : i≠j) (hik : i≠k) (hiy : i≠y) (hyj : y≠j) (hyk : y≠k)
    (G : ℝ→ℝ) (hd : GlobalApprox α 2 d (planeShear G)) :
    WholeAddable α (5*d+2) {j,k} univ (fun x=>min (G (x j)) (G (x k))) ∧
    WholeAddable α (5*d+2) {j,k} univ (fun x=>max (G (x j)) (G (x k))) := by
  let S : Set (Fin m) := {j,k}
  have H (v : Fin m) (hv : v∈S) :
      WholeAddable α d S univ (fun x=>G (x v)) :=
    WholeAddable.ofUnary hα hα' _ hv (fun _ _ => mem_univ _) (Upper.unary_global hd)
  have J := H j (by simp [S])
  have K := H k (by simp [S])
  have HI (x : V m) (_ : x∈(univ : Set (V m))) (z : V m) (_ : ∀i∈S,z i=x i) :
      z∈(univ : Set (V m)) := mem_univ _
  have spare (z : Fin m) (_ : z∉S) : ∃ w∉S,w≠z := by
    by_cases h : z=i
    · exact ⟨y,by simp [S,hyj,hyk],h ▸ hiy.symm⟩
    · exact ⟨i,by simp [S,hij,hik],Ne.symm h⟩
  have hrelu : GlobalApprox α 2 2 (planeShear (fun x=>max x 0)) := by
    simpa using hingeShear_global α 0 1 hα hα'
  have hp := ((K.sub J HI).borrow hα hα' hrelu HI spare)
  have lo := K.sub hp HI
  have up := J.add hp HI
  have e : d+(2*(d+d)+2)=5*d+2 := by omega
  rw [e] at lo up
  constructor
  · convert lo using 1
    funext x; change min (G (x j)) (G (x k)) = G (x k)-max (G (x k)-G (x j)) 0
    rcases le_total (G (x j)) (G (x k)) with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h)]; ring
  · convert up using 1
    funext x; change max (G (x j)) (G (x k)) = G (x j)+max (G (x k)-G (x j)) 0
    rcases le_total (G (x j)) (G (x k)) with h|h
    · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (sub_nonpos.mpr h)]; ring

end CW4

noncomputable section
namespace CW4
open Set
/-- The actual min and max of two integer-lattice distances used by the
    decoder, as genuine width-m shears uniform on each full compact K.
    The strip restricts only the two controls: every dirty register is free. -/
theorem whole_distance_shears {m : ℕ} {α : ℝ} (hα : 0<α) (hα' : α<1)
    (n : ℕ) (hn : 2≤n) (i j k y : Fin m)
    (hij : i≠j) (hik : i≠k) (hiy : i≠y) (hyj : y≠j) (hyk : y≠k)
    (K : Set (V m)) (hK : IsCompact K)
    (hstrip : ∀ x∈K, |x j|≤(2:ℝ)^(n-2)-2 ∧ |x k|≤(2:ℝ)^(n-2)-2)
    (target : Fin m) (ht : target∉({j,k}:Set (Fin m))) (c : ℝ) :
    ApproxOn α m (5*(6+2*n)+2) K (fun x a => if a=target then x a+c*
      min ‖(x j:AddCircle (1:ℝ))‖ ‖(x k:AddCircle (1:ℝ))‖ else x a) ∧
    ApproxOn α m (5*(6+2*n)+2) K (fun x a => if a=target then x a+c*
      max ‖(x j:AddCircle (1:ℝ))‖ ‖(x k:AddCircle (1:ℝ))‖ else x a) := by
  obtain ⟨G,hG,he⟩ := Upper.readD_ext hα hα' n hn
  obtain ⟨lo,up⟩ := whole_minmax hα hα' i j k y hij hik hiy hyj hyk G hG
  have lj (x) (hx : x∈K) : G (x j)=‖(x j:AddCircle (1:ℝ))‖ :=
    (he _ (hstrip x hx).1).trans (Upper.readD_eq_norm _)
  have lk (x) (hx : x∈K) : G (x k)=‖(x k:AddCircle (1:ℝ))‖ :=
    (he _ (hstrip x hx).2).trans (Upper.readD_eq_norm _)
  constructor
  · intro ε hε; obtain ⟨N,hw,hd,hh⟩ := lo.run target ht c K hK (subset_univ _) ε hε
    exact ⟨N,hw,hd,fun x hx => by simpa only [lj x hx,lk x hx] using hh x hx⟩
  · intro ε hε; obtain ⟨N,hw,hd,hh⟩ := up.run target ht c K hK (subset_univ _) ε hε
    exact ⟨N,hw,hd,fun x hx => by simpa only [lj x hx,lk x hx] using hh x hx⟩

end CW4
