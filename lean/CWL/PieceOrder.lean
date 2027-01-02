import CWL.ArcMerge
import CWL.PivotOrder

/-! Geometric rank facts for *physical* maximal straight runs, defined on
original input domains with any holes left by preceding erasures. -/
noncomputable section
namespace CWL
open Set Geometry

def intervalInterior (u v : ℝ) := Ioo (min u v) (max u v)

theorem GeoPiece.proj_delta {z : ℝ → Vec 2} {a b : ℝ} (P : GeoPiece z a b)
    (j : Fin 2) {x y : ℝ} (hx : x ∈ P.domain) (hy : y ∈ P.domain) :
    z y j - z x j = (P.τ y-P.τ x)*P.dir j := by
  rw [P.affine x hx,P.affine y hy]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem GeoPiece.tau_strict {z : ℝ → Vec 2} {a b : ℝ} (P : GeoPiece z a b)
    {x y : ℝ} (hx : x ∈ P.domain) (hy : y ∈ P.domain) (ord : x≤y)
    (hn : z x ≠ z y) : P.τ x < P.τ y := by
  refine lt_of_le_of_ne (P.mono hx hy ord) ?_
  intro h; apply hn; rw [P.affine x hx,P.affine y hy,h]

theorem GeoPiece.proj_order {z : ℝ → Vec 2} {a b : ℝ} (P : GeoPiece z a b)
    (j : Fin 2) (he : z a j ≠ z b j) {x y : ℝ} (hx : x ∈ P.domain) (hy : y ∈ P.domain)
    (ord : x ≤ y) (hn : z x ≠ z y) :
    if z a j < z b j then z x j < z y j else z y j < z x j := by
  have h₁ := P.proj_delta j P.first P.last
  have h₂ := P.proj_delta j hx hy
  have hp := sub_pos.mpr (P.tau_strict P.first P.last (P.ordered P.last).1 (fun e => he (congrFun e j)))
  have hq := sub_pos.mpr (P.tau_strict hx hy ord hn)
  split
  next h =>
    have hd : 0<P.dir j := (mul_pos_iff_of_pos_left hp).mp (h₁ ▸ sub_pos.mpr h)
    exact sub_pos.mp (h₂ ▸ mul_pos hq hd)
  next h =>
    have hd : P.dir j<0 := by
      by_contra! hh
      have hn := mul_nonneg hp.le hh
      rw [← h₁] at hn
      exact he (le_antisymm (sub_nonneg.mp hn) (le_of_not_gt h))
    exact sub_neg.mp (h₂ ▸ mul_neg_of_pos_of_neg hq hd)

theorem GeoPiece.proj_interior {z : ℝ → Vec 2} {a b : ℝ} (P : GeoPiece z a b)
    (j : Fin 2) (he : z a j ≠ z b j) {x : ℝ} (hx : x ∈ P.domain)
    (h₁ : z a ≠ z x) (h₂ : z x ≠ z b) : z x j ∈ intervalInterior (z a j) (z b j) := by
  have p := P.proj_order j he P.first hx (P.ordered hx).1 h₁
  have q := P.proj_order j he hx P.last (P.ordered hx).2 h₂
  rcases lt_or_gt_of_ne he with h|h
  · simpa [intervalInterior,h,min_eq_left h.le,max_eq_right h.le] using
      And.intro (by simpa [h] using p : z a j < z x j) (by simpa [h] using q : z x j < z b j)
  · have hh := not_lt.mpr h.le
    simpa [intervalInterior,min_eq_right h.le,max_eq_left h.le] using
      And.intro (by simpa [hh] using q : z b j < z x j) (by simpa [hh] using p : z x j < z a j)

private theorem interior_coordinate {u v t : ℝ} (hi : t ∈ intervalInterior u v) :
    ∃ s ∈ Icc (0:ℝ) 1, u+s*(v-u)=t := by
  rcases le_total u v with h|h
  · obtain ⟨h₁,h₂⟩ : u<t ∧ t<v := by simpa [intervalInterior,min_eq_left h,max_eq_right h] using hi
    have hd := sub_pos.mpr (h₁.trans h₂)
    refine ⟨(t-u)/(v-u),⟨(div_pos (sub_pos.mpr h₁) hd).le,(div_le_iff₀ hd).mpr (by linarith)⟩,?_⟩
    rw [div_mul_cancel₀ _ (ne_of_gt hd)]; ring
  · obtain ⟨h₁,h₂⟩ : v<t ∧ t<u := by simpa [intervalInterior,min_eq_right h,max_eq_left h] using hi
    have hd := sub_pos.mpr (h₁.trans h₂)
    refine ⟨(u-t)/(u-v),⟨(div_pos (sub_pos.mpr h₂) hd).le,(div_le_iff₀ hd).mpr (by linarith)⟩,?_⟩
    rw [show v-u = -(u-v) by ring,mul_neg,div_mul_cancel₀ _ (ne_of_gt hd)]; ring

/-- Interior projected values of a run are attained by actual original input
parameters. This is false without the filled-parameter condition on GeoPiece. -/
theorem GeoPiece.hit_projection {z : ℝ → Vec 2} {a b : ℝ} (P : GeoPiece z a b)
    (j : Fin 2) {t : ℝ} (ht : t ∈ intervalInterior (z a j) (z b j)) :
    ∃ x ∈ P.domain, z x j = t := by
  obtain ⟨s,hs,hv⟩ := interior_coordinate ht
  have p := P.mono P.first P.last (P.ordered P.last).1
  let u := P.τ a+s*(P.τ b-P.τ a)
  have hu : u ∈ Icc (P.τ a) (P.τ b) := by
    constructor
    · dsimp [u]; nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr p)]
    · dsimp [u]; nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr p)]
  obtain ⟨x,hx,ex⟩ := P.filled a P.first b P.last (P.ordered P.last).1 u hu
  refine ⟨x,hx.1,?_⟩
  have h₁ := P.proj_delta j P.first hx.1
  have h₂ := P.proj_delta j P.first P.last
  rw [ex] at h₁
  rw [←hv,h₂]
  dsimp [u] at h₁
  nlinarith only [h₁]

theorem intervalInterior_ne_last {u v t : ℝ} (ht : t ∈ intervalInterior u v) : t ≠ v := by
  intro h; subst t
  exact (le_total u v).elim
    (fun hv => (lt_irrefl v) (by simpa [intervalInterior,max_eq_right hv] using ht.2))
    (fun hv => (lt_irrefl v) (by simpa [intervalInterior,min_eq_right hv] using ht.1))

/-- An overlap of open projections on the same carrier would give two equal
states separated in chronological time by the end of the first run, contrary
to NoReturn. This includes constant-support lines and endpoint contacts. -/
theorem GeoPiece.disjoint_projections {z : ℝ → Vec 2} {a b c d : ℝ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d) (K : Set ℝ) (nr : NoReturn z K)
    (hP : P.domain ⊆ K) (hQ : Q.domain ⊆ K) (sep : b≤c) (carrier : Wire 2)
    (hp : ∀ t ∈ P.domain, ∃ u, carrier.atParam u = z t)
    (hq : ∀ t ∈ Q.domain, ∃ u, carrier.atParam u = z t) :
    Disjoint (intervalInterior (z a (pivot carrier)) (z b (pivot carrier)))
      (intervalInterior (z c (pivot carrier)) (z d (pivot carrier))) := by
  apply Set.disjoint_left.mpr
  intro t ht ht'
  obtain ⟨x,hx,px⟩ := P.hit_projection (pivot carrier) ht
  obtain ⟨y,hy,py⟩ := Q.hit_projection (pivot carrier) ht'
  have eq := pivot_separates carrier (hp x hx) (hq y hy) (px.trans py.symm)
  have mid := nr (hP hx) (hQ hy) (hP P.last) (P.ordered hx).2 (sep.trans (Q.ordered hy).1) eq
  exact intervalInterior_ne_last ht (px.symm.trans (congrFun mid (pivot carrier)).symm)

#print axioms GeoPiece.proj_order
#print axioms GeoPiece.disjoint_projections
end CWL
