import CWL.ArcMerge
import Mathlib.Tactic.Abel

/-! Maximal straight-edge reduction for original-domain geometric chains. -/
noncomputable section
open Set
namespace CWL

/-- Two affine pieces sharing two distinct states have proportional
nonzero directions, irrespective of their particular parametrizations. -/
theorem GeoPiece.proportional_of_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b c d x y : ℝ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hx : x ∈ P.domain ∩ Q.domain) (hy : y ∈ P.domain ∩ Q.domain)
    (hne : z x ≠ z y) :
    ∃ r : ℝ, r ≠ 0 ∧ Q.dir = r • P.dir := by
  have hP : P.τ y-P.τ x ≠ 0 := by
    intro h
    exact hne (by rw [P.affine x hx.1,P.affine y hy.1,sub_eq_zero.mp h])
  have hQ : Q.τ y-Q.τ x ≠ 0 := by
    intro h
    exact hne (by rw [Q.affine x hx.2,Q.affine y hy.2,sub_eq_zero.mp h])
  have hp : (P.τ y-P.τ x) • P.dir = z y-z x := by
    rw [sub_smul,P.affine y hy.1,P.affine x hx.1]; abel
  have hq : (Q.τ y-Q.τ x) • Q.dir = z y-z x := by
    rw [sub_smul,Q.affine y hy.2,Q.affine x hx.2]; abel
  refine ⟨(Q.τ y-Q.τ x)⁻¹ * (P.τ y-P.τ x),mul_ne_zero (inv_ne_zero hQ) hP,?_⟩
  calc
    Q.dir = (Q.τ y-Q.τ x)⁻¹ • ((Q.τ y-Q.τ x) • Q.dir) := (inv_smul_smul₀ hQ _).symm
    _ = (Q.τ y-Q.τ x)⁻¹ • ((P.τ y-P.τ x) • P.dir) := by rw [hq,hp]
    _ = _ := by rw [smul_smul]

/-- Consecutive pieces glued at one state and having proportional directions
necessarily have the corresponding affine base shift. -/
theorem GeoPiece.collinear_base {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b c d : ℝ} (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hg : z b = z c) {s : ℝ} (h : Q.dir = s • P.dir) :
    ∃ r : ℝ, Q.base = P.base + r • P.dir := by
  refine ⟨P.τ b-Q.τ c*s,?_⟩
  calc
    Q.base = z c - Q.τ c • Q.dir := by rw [Q.affine c Q.first]; abel
    _ = P.base + P.τ b • P.dir - Q.τ c • (s • P.dir) := by
      rw [←hg,P.affine b P.last,h]
    _ = _ := by rw [sub_smul,smul_smul]; abel

/-- One maximal edge, or a first nonconstant edge followed by a reduced
tail. Adjacent directions are nonproportional, so two adjacent pieces
cannot remain on the same straight support. -/
inductive ReducedTail {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℝ → E) : {a b : ℝ} → GeoPiece z a b → ℝ → Set ℝ → ℕ → Prop
  | single {a b : ℝ} (P : GeoPiece z a b) :
      ReducedTail z P b P.domain 1
  | cons {a b c d e : ℝ} {K : Set ℝ} {n : ℕ}
      (P : GeoPiece z a b) (Q : GeoPiece z c d)
      (hbc : b ≤ c) (hglue : z b = z c)
      (hP : z a ≠ z b) (hQ : z c ≠ z d)
      (hdir : ¬ ∃ r : ℝ, Q.dir = r • P.dir)
      (T : ReducedTail z Q e K n) :
      ReducedTail z P e (P.domain ∪ K) (n+1)

theorem ReducedTail.chain {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b e : ℝ} {K : Set ℝ} {n : ℕ}
    {P : GeoPiece z a b} (T : ReducedTail z P e K n) : GeoChain z a e K n := by
  induction T with
  | single P => exact .single P
  | cons P Q hbc hg _ _ _ _ ih => exact .cons P hbc hg ih

theorem ReducedTail.head_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b e : ℝ} {K : Set ℝ} {n : ℕ}
    {P : GeoPiece z a b} (T : ReducedTail z P e K n) : P.domain ⊆ K := by
  cases T
  · exact Subset.rfl
  · exact subset_union_left

theorem ReducedTail.positive {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b e : ℝ} {K : Set ℝ} {n : ℕ}
    {P : GeoPiece z a b} (T : ReducedTail z P e K n) : 0<n := by
  cases T <;> omega

/-- Prepending an edge to a reduced tail needs either one nonparallel new
edge or one merge with the first edge of the tail. No-return ensures that
this merge never introduces a reversal and preserves the next true corner. -/
theorem ReducedTail.prepend {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b c d e : ℝ} {K : Set ℝ} {n : ℕ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (T : ReducedTail z Q e K n)
    (hbc : b ≤ c) (hg : z b = z c) (hn : NoReturn z (P.domain ∪ K)) :
    ∃ f, ∃ (R : GeoPiece z a f) (m : ℕ), m ≤ n+1 ∧
      ReducedTail z R e (P.domain ∪ K) m := by
  by_cases hmerge : z a = z b ∨ z c = z d ∨ ∃ s : ℝ, Q.dir = s • P.dir
  · have hmerge' : z a = z b ∨ z c = z d ∨
        ∃ r s : ℝ, Q.base = P.base+r • P.dir ∧ Q.dir=s • P.dir := by
      rcases hmerge with h|h|⟨s,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · obtain ⟨r,hr⟩ := P.collinear_base Q hg h
        exact Or.inr (Or.inr ⟨r,s,hr,h⟩)
    have hPQ : NoReturn z (P.domain ∪ Q.domain) := noReturn_mono hn (by
      intro x hx; exact hx.elim Or.inl (fun hx => Or.inr (T.head_subset hx)))
    obtain ⟨R,hR,hwire⟩ := P.merge_collinear Q hbc hg hPQ hmerge'
    cases T with
    | single Q =>
      refine ⟨d,R,1,by omega,?_⟩
      rw [←hR]; exact .single R
    | @cons c d f g e K' n' Q U hdf hdu hQ hU hdir Tail =>
      have hQaR : c ∈ R.domain := by rw [hR]; exact Or.inr Q.first
      have hQbR : d ∈ R.domain := by rw [hR]; exact Or.inr Q.last
      have hRnc : z a ≠ z d := by
        intro he
        have ah : a ≤ c := (P.ordered P.first).2.trans hbc
        exact hQ (by
          exact (hn (Or.inl P.first) (Or.inr (Or.inl Q.last))
            (Or.inr (Or.inl Q.first)) ah (Q.ordered Q.first).2 he).trans he)
      obtain ⟨r,hr,hr'⟩ := R.proportional_of_two Q ⟨hQaR,Q.first⟩ ⟨hQbR,Q.last⟩ hQ
      have hdir' : ¬ ∃ s : ℝ, U.dir = s • R.dir := by
        rintro ⟨s,hs⟩
        apply hdir
        refine ⟨s/r,?_⟩
        rw [hr',smul_smul]
        have he : s/r*r = s := by field_simp
        rwa [he]
      refine ⟨d,R,n'+1,by omega,?_⟩
      rw [←union_assoc,←hR]
      exact .cons R U hdf hdu hRnc hU hdir' Tail
  · have hP : z a ≠ z b := fun h => hmerge (Or.inl h)
    have hQ : z c ≠ z d := fun h => hmerge (Or.inr (Or.inl h))
    have hdir : ¬ ∃ s : ℝ, Q.dir = s • P.dir := fun h => hmerge (Or.inr (Or.inr h))
    exact ⟨b,P,n+1,le_rfl,.cons P Q hbc hg hP hQ hdir T⟩

/-- Coalesce all constant / consecutive collinear pieces of an actual
retained no-return geometric chain. The output has precisely maximal
nonconstant straight runs, except the one-point chain. -/
theorem GeoChain.reduce {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} {K : Set ℝ} {n : ℕ}
    (C : GeoChain z a b K n) (hn : NoReturn z K) :
    ∃ f, ∃ (P : GeoPiece z a f) (m : ℕ), m ≤ n ∧ ReducedTail z P b K m := by
  induction C with
  | single P => exact ⟨_,P,1,le_rfl,.single P⟩
  | @cons a b c d K n P hbc hg Tail ih =>
    obtain ⟨f,Q,m,hm,T⟩ := ih (noReturn_mono hn subset_union_right)
    obtain ⟨e,R,m',hm',T'⟩ := T.prepend P Q hbc hg hn
    exact ⟨e,R,m',hm'.trans (Nat.succ_le_succ hm),T'⟩


/-- The corner test is purely a geometric implication for adjacent
nonconstant, nonparallel pieces of the actual retained curve. In a
canonical finite line arrangement, the candidate set is just the pairwise
nonparallel intersections. -/
def CornerTest {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℝ → E) (K : Set ℝ) (F : Finset E) : Prop :=
  ∀ (a b c d : ℝ) (P : GeoPiece z a b) (Q : GeoPiece z c d),
    P.domain ⊆ K → Q.domain ⊆ K → z b = z c →
    z a ≠ z b → z c ≠ z d → (¬ ∃ r : ℝ, Q.dir = r • P.dir) →
    z b ∈ F

theorem CornerTest.mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {K D : Set ℝ} {F : Finset E}
    (h : CornerTest z K F) (hs : D ⊆ K) : CornerTest z D F := by
  intro a b c d P Q hP hQ hg hPn hQn hdir
  exact h a b c d P Q (hP.trans hs) (hQ.trans hs) hg hPn hQn hdir

/-- True turns are distinct by no-return. We track a witness to every turn
at an original input at or after the end of the first maximal edge. -/
theorem ReducedTail.corner_set {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b e : ℝ} {K : Set ℝ} {n : ℕ}
    {P : GeoPiece z a b} (T : ReducedTail z P e K n)
    (hn : NoReturn z K) (F : Finset E) (hc : CornerTest z K F) :
    ∃ S : Finset E, S ⊆ F ∧ S.card+1=n ∧
      ∀ q ∈ S, ∃ x ∈ K, b ≤ x ∧ z x = q := by
  classical
  induction T with
  | single P => exact ⟨∅,by simp,by simp,by simp⟩
  | @cons a b c d e K n P Q hbc hg hPn hQn hdir Tail ih =>
    obtain ⟨S,hS,hN,hW⟩ := ih (noReturn_mono hn subset_union_right)
      (hc.mono subset_union_right)
    have hmem : z b ∈ F := hc a b c d P Q subset_union_left
      (Tail.head_subset.trans subset_union_right) hg hPn hQn hdir
    have hnot : z b ∉ S := by
      intro h
      obtain ⟨x,hxK,hdx,he⟩ := hW (z b) h
      have hcK : c ∈ K := Tail.head_subset Q.first
      have hdK : d ∈ K := Tail.head_subset Q.last
      have hcd : c ≤ d := (Q.ordered Q.first).2
      exact hQn (hn (Or.inr hcK) (Or.inr hxK) (Or.inr hdK) hcd hdx
        (hg.symm.trans he.symm)).symm
    refine ⟨insert (z b) S,?_,?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with hq|hq
      · rwa [hq]
      · exact hS hq
    · rw [Finset.card_insert_of_notMem hnot]; omega
    · intro q hq
      rcases Finset.mem_insert.mp hq with hq|hq
      · exact ⟨b,Or.inl P.last,le_rfl,hq.symm⟩
      · obtain ⟨x,hx,hdx,hxq⟩ := hW q hq
        exact ⟨x,Or.inr hx,hbc.trans ((Q.ordered Q.first).2.trans hdx),hxq⟩

theorem ReducedTail.edge_count {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b e : ℝ} {K : Set ℝ} {n : ℕ}
    {P : GeoPiece z a b} (T : ReducedTail z P e K n)
    (hn : NoReturn z K) (F : Finset E) (hc : CornerTest z K F) :
    n ≤ F.card+1 := by
  obtain ⟨S,hS,hN,hW⟩ := T.corner_set hn F hc
  rw [←hN]
  exact Nat.succ_le_succ (Finset.card_le_card hS)


end CWL
#print axioms CWL.GeoPiece.proportional_of_two
#print axioms CWL.ReducedTail.prepend
#print axioms CWL.GeoChain.reduce

#print axioms CWL.ReducedTail.corner_set
#print axioms CWL.ReducedTail.edge_count
