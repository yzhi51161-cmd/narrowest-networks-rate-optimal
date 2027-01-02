import CW4.Basic

/-! Dummy zero neurons convert at-most-width networks into exact-width
networks without changing the hidden depth, activation slope, or evaluated map. -/
noncomputable section
namespace CW4
open Set

def zeroPadLin (h w : ℕ) : V h →ₗ[ℝ] V w where
  toFun x := fun j => if hj : j.val<h then x ⟨j.val,hj⟩ else 0
  map_add' x y := by
    funext j
    by_cases hj : j.val<h <;> simp [hj]
  map_smul' c x := by
    funext j
    by_cases hj : j.val<h <;> simp [hj]

def unpadLin {h w : ℕ} (hw : h ≤ w) : V w →ₗ[ℝ] V h where
  toFun x := fun j => x (Fin.castLE hw j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On each original coordinate the padded layer uses exactly the original
activation. Every extra neuron has zero preactivation, hence zero output. -/
theorem unpad_act_pad {h w : ℕ} (hw : h≤w) (α : ℝ) (x : V h) :
    unpadLin hw (act α (zeroPadLin h w x)) = act α x := by
  funext j
  simp [unpadLin,zeroPadLin,act]

/-- Exact width is no stronger than bounded width, even at depth zero.
Padding only changes the sizes of intermediate affine maps. -/
theorem Net.pad_hidden {α : ℝ} {i o w : ℕ} (n : Net α i o) (hn : BoundWidth w n) :
    ∃ q : Net α i o, ExactWidth w q ∧ q.depth = n.depth ∧ q.eval = n.eval := by
  induction n with
  | out A => exact ⟨.out A,by simp [ExactWidth,Net.widths],rfl,rfl⟩
  | @layer i h o A t ih =>
    have hh : h≤w := hn h (by simp [Net.widths])
    have ht : BoundWidth w t := fun d hd => hn d (by simp [Net.widths,hd])
    obtain ⟨r,hr,hd,he⟩ := ih ht
    refine ⟨.layer ((zeroPadLin h w).toAffineMap.comp A) (r.pre (unpadLin hh).toAffineMap), ?_, ?_, ?_⟩
    · intro d hd
      simp only [Net.widths,Net.widths_pre,List.mem_cons] at hd
      exact hd.elim id (hr d)
    · simpa only [Net.depth,Net.widths,Net.widths_pre,List.length_cons] using congrArg (·+1) hd
    · funext x
      simp only [Net.eval,Net.eval_pre,AffineMap.comp_apply,
        LinearMap.coe_toAffineMap,unpad_act_pad,he]

def ApproxOnAtMost {i o : ℕ} (α : ℝ) (w D : ℕ) (K : Set (V i)) (F : V i → V o) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ n : Net α i o, BoundWidth w n ∧ n.depth≤D ∧
    ∀ x∈K, ∀ j, |n.eval x j-F x j|<ε

theorem approxOnAtMost_iff {i o : ℕ} {α : ℝ} {w D : ℕ} {K : Set (V i)} {F : V i→V o} :
    ApproxOnAtMost α w D K F ↔ ApproxOn α w D K F := by
  constructor
  · intro h ε hε
    obtain ⟨n,hn,hd,he⟩ := h ε hε
    obtain ⟨q,hq,hd',he'⟩ := n.pad_hidden hn
    exact ⟨q,hq,by rwa [hd'],by simpa only [he'] using he⟩
  · intro h ε hε
    obtain ⟨n,hn,hd,he⟩ := h ε hε
    exact ⟨n,fun d hmem => (hn d hmem).le,hd,he⟩

/-- Scalar premise when "width two" means "at most two" hidden neurons. -/
def ScalarAtMostP (C α : ℝ) : Prop :=
  ∀ f : ℝ→ℝ, UnitC2 f → ∀ L : ℕ, 1≤L →
    ∃ p : ℝ→ℝ, SplineOn p ∧ (∀ x∈seg, |p x-f x|≤C/(L:ℝ)^4) ∧
      ∀ K : Set (V 2), IsCompact K → (∀ x∈K, x 0∈seg) →
        ApproxOnAtMost α 2 L K (fun x => vec2 (x 0) (x 1+p (x 0)))

def AtMostWidthPremise : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ α : ℝ, 0<α → α<1 → ScalarAtMostP C α

theorem AtMostWidthPremise.toPlanar (P : AtMostWidthPremise) : PlanarPremise := by
  obtain ⟨C,hC,h⟩ := P
  refine ⟨C,hC,fun α hα hα' f hf L hL => ?_⟩
  obtain ⟨p,hp,he,hn⟩ := h α hα hα' f hf L hL
  exact ⟨p,hp,he,fun K hK hK' => approxOnAtMost_iff.mp (hn K hK hK')⟩

#print axioms CW4.Net.pad_hidden
#print axioms CW4.AtMostWidthPremise.toPlanar

end CW4
