import CWL.CanonicalArcCore
import CWL.OrderedPush
import CWL.FiniteContact

/-! Exact link from original-input earliest/latest contact to finite
oriented geometric segment contact. Zero-direction segments and endpoint
ties are handled without selecting a unique original representative. -/
noncomputable section
namespace CWL
open CW4 Set Geometry

structure OrientedSource (z : ℝ → V 2) (D : Set ℝ) (e : Wire 2) where
  param : ℝ → ℝ
  bounded : ∀ x ∈ D, param x ∈ Icc (0:ℝ) 1
  monotone : MonotoneOn param D
  correct : ∀ x ∈ D, z x = e.atParam (param x)
  filled : ∀ t ∈ Icc (0:ℝ) 1, ∃ x ∈ D, z x = e.atParam t

def GeometricSegment {z : ℝ → V 2} {a b : ℝ} (_P : GeoPiece z a b) : Wire 2 :=
  ⟨z a,z b-z a⟩

/-- The actual original-domain piece and its whole oriented geometric
segment have exactly the same image and compatible traversal order. -/
def source_of_piece {z : ℝ → V 2} {a b : ℝ} (P : GeoPiece z a b) :
    OrientedSource z P.domain (GeometricSegment P) := by
  classical
  have hfill (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ x ∈ P.domain, z x = (GeometricSegment P).atParam t := by
    obtain ⟨x,hx,he⟩ := P.interpolated_state t ht
    exact ⟨x,hx,by simpa [GeometricSegment,Wire.atParam,add_comm] using he⟩
  by_cases he : z a = z b
  · refine ⟨fun _ => 0,fun _ _ => by simp,fun _ _ _ _ _ => le_rfl,?_,hfill⟩
    intro x hx
    have hz := P.simple P.first P.last hx (P.ordered hx).1 (P.ordered hx).2 he
    simpa [GeometricSegment,Wire.atParam] using hz
  · have hτ := (P.nonconstant_coord he).2
    let δ := P.τ b-P.τ a
    have hd : 0 < δ := sub_pos.mpr hτ
    let t : ℝ → ℝ := fun x => (P.τ x-P.τ a)/δ
    refine ⟨t,?_,?_,?_,hfill⟩
    · intro x hx
      have h₁ := P.mono P.first hx (P.ordered hx).1
      have h₂ := P.mono hx P.last (P.ordered hx).2
      exact ⟨div_nonneg (sub_nonneg.mpr h₁) hd.le, (div_le_one hd).mpr (by dsimp [δ]; linarith)⟩
    · intro x hx y hy hxy
      exact (div_le_div_iff_of_pos_right hd).mpr (sub_le_sub_right (P.mono hx hy hxy) _)
    · intro x hx
      unfold GeometricSegment
      rw [P.affine x hx,P.affine a P.first,P.affine b P.last]
      funext i
      simp [Wire.atParam_coord,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,t,δ]
      field_simp [sub_ne_zero.mpr hτ.ne.symm]
      <;> ring

/-- An ordered chain view retains its original source domain for every
geometric occurrence, not merely its support line. -/
structure OrderedSegmentView (z : ℝ → V 2) (K : Set ℝ) (n : ℕ) where
  pieces : Fin n → Set ℝ
  segments : Fin n → Wire 2
  source : ∀ j, OrientedSource z (pieces j) (segments j)
  inside : ∀ j, pieces j ⊆ K
  cover : ∀ x ∈ K, ∃ j, x ∈ pieces j
  order : ∀ i j, i < j → ∀ x ∈ pieces i, ∀ y ∈ pieces j, x ≤ y

/-- Earliest scalar-input contact and the lexicographically earliest
finite-geometric contact yield exactly the same real point. The result
does not assume distinct source domains at shared vertices. -/
theorem earliest_projection {z : ℝ → V 2} {K D : Set ℝ} {n : ℕ}
    (old : OrderedSegmentView z K n) (e : Wire 2) (incoming : OrientedSource z D e)
    {c d : ℝ} (hcontact : EarliestLatest z K D c d)
    {i : Fin n} {s t : ℝ}
    (hh : SegmentHit (old.segments i) e s t)
    (hfirst : Earliest (old.segments i) e s)
    (hindex : ∀ j u v, SegmentHit (old.segments j) e u v → i ≤ j) :
    z c = (old.segments i).atParam s := by
  obtain ⟨k,hk⟩ := old.cover c hcontact.old_mem
  let oldC := old.source k
  let oldI := old.source i
  have hc_hit : SegmentHit (old.segments k) e (oldC.param c) (incoming.param d) := by
    exact ⟨oldC.bounded c hk,incoming.bounded d hcontact.new_mem,
      (oldC.correct c hk).symm.trans (hcontact.state_eq.trans (incoming.correct d hcontact.new_mem))⟩
  have hik : i ≤ k := hindex k _ _ hc_hit
  obtain ⟨x,hx,hxe⟩ := oldI.filled s hh.1
  obtain ⟨y,hy,hye⟩ := incoming.filled t hh.2.1
  have hxy : z x = z y := hxe.trans (hh.2.2.trans hye.symm)
  have hcx : c ≤ x := hcontact.earliest x (old.inside i hx) y hy hxy
  by_cases he : i=k
  · subst k
    have hsame : (old.segments i).atParam (oldI.param x) = (old.segments i).atParam s :=
      (oldI.correct x hx).symm.trans hxe
    by_cases hn : (old.segments i).dir=0
    · rw [oldI.correct c hk]
      simp [Wire.atParam,hn]
    · have hpx : oldI.param x = s := by
        by_contra h
        apply hn
        have hs' : (oldI.param x-s) • (old.segments i).dir = 0 := by
          rw [sub_smul]
          have hh : oldI.param x • (old.segments i).dir =
              s • (old.segments i).dir := add_right_cancel hsame
          rw [hh,sub_self]
        exact (smul_eq_zero.mp hs').resolve_left (sub_ne_zero.mpr h)
      have hu : oldI.param c ≤ s := (oldI.monotone hk hx hcx).trans_eq hpx
      have hv : s ≤ oldI.param c := hfirst _ _ hc_hit
      rw [oldI.correct c hk,le_antisymm hu hv]
  · have hik' : i < k := lt_of_le_of_ne hik he
    have hxc := old.order i k hik' x hx c hk
    rw [le_antisymm hcx hxc]
    exact hxe

/-- The new retained state at the cut agrees with the chosen geometric
contact; different admissible endpoint representatives cannot affect it. -/
theorem latest_projection {z : ℝ → V 2} {K D : Set ℝ} {n : ℕ}
    (old : OrderedSegmentView z K n) (e : Wire 2) (incoming : OrientedSource z D e)
    {c d : ℝ} (hcontact : EarliestLatest z K D c d)
    {i : Fin n} {s t : ℝ}
    (hh : SegmentHit (old.segments i) e s t)
    (hfirst : Earliest (old.segments i) e s)
    (hindex : ∀ j u v, SegmentHit (old.segments j) e u v → i ≤ j) :
    z d = e.atParam t :=
  hcontact.state_eq.symm.trans ((earliest_projection old e incoming hcontact hh hfirst hindex).trans hh.2.2)

#print axioms earliest_projection
#print axioms latest_projection
end CWL
