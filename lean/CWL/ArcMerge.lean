import CWL.LoopStep
import Mathlib.Tactic.FinCases

/-! Finite chains of compact ordered affine pieces with exact original-input
domains, including historical skipped gaps. -/
noncomputable section
open Set
namespace CWL

/-- Geometric data of a primitive (possibly constant) ordered affine piece.
The scalar coordinate fills every intermediate value even when the
original input domain has holes from previous loop erasures. -/
structure GeoPiece {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℝ → E) (a b : ℝ) where
  domain : Set ℝ
  compact : IsCompact domain
  ordered : domain ⊆ Icc a b
  first : a ∈ domain
  last : b ∈ domain
  τ : ℝ → ℝ
  base : E
  dir : E
  mono : MonotoneOn τ domain
  filled : FillsBetween τ domain
  affine : ∀ x ∈ domain, z x = base + τ x • dir

def GeoPiece.point {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℝ → E) (a : ℝ) : GeoPiece z a a where
  domain := {a}
  compact := isCompact_singleton
  ordered := by simp
  first := by simp
  last := by simp
  τ := fun _ => 0
  base := z a
  dir := 0
  mono := by intro x hx y hy hxy; exact le_rfl
  filled := by
    intro x hx y hy hxy t ht
    have ht' : t = 0 := le_antisymm ht.2 ht.1
    exact ⟨x,⟨hx,le_rfl,hxy⟩,ht'.symm⟩
  affine := by intro x hx; rw [mem_singleton_iff.mp hx]; simp

def GeoPiece.clip {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {u v a b : ℝ} (P : GeoPiece z u v)
    (ha : a ∈ P.domain) (hb : b ∈ P.domain) (hab : a ≤ b) : GeoPiece z a b where
  domain := P.domain ∩ Icc a b
  compact := P.compact.inter_right isClosed_Icc
  ordered := inter_subset_right
  first := ⟨ha,le_rfl,hab⟩
  last := ⟨hb,hab,le_rfl⟩
  τ := P.τ
  base := P.base
  dir := P.dir
  mono := P.mono.mono inter_subset_left
  filled := P.filled.clip
  affine := fun x hx => P.affine x hx.1

theorem GeoPiece.simple {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} (P : GeoPiece z a b) : NoReturn z P.domain := by
  intro x y t hx hy ht hxt hty hxy
  have he : P.base + P.τ x • P.dir = P.base + P.τ y • P.dir := by
    rwa [←P.affine x hx,←P.affine y hy]
  have H := NoReturn.of_monotone_affine P.domain P.τ P.base P.dir P.mono
      hx hy ht hxt hty he
  change P.base + P.τ t • P.dir = P.base + P.τ x • P.dir at H
  rwa [←P.affine t ht,←P.affine x hx] at H

/-- An ordered geometric chain may jump over an old or newly erased input
span, but consecutive endpoint states agree exactly. -/
inductive GeoChain {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℝ → E) : ℝ → ℝ → Set ℝ → ℕ → Prop
  | single {a b : ℝ} (P : GeoPiece z a b) : GeoChain z a b P.domain 1
  | cons {a b c d : ℝ} {K : Set ℝ} {n : ℕ}
      (P : GeoPiece z a b) (hbc : b ≤ c) (hglue : z b = z c)
      (tail : GeoChain z c d K n) : GeoChain z a d (P.domain ∪ K) (n+1)

theorem GeoChain.compact {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} {K : Set ℝ} {n : ℕ} (C : GeoChain z a b K n) :
    IsCompact K := by
  induction C with
  | single P => exact P.compact
  | cons P _ _ _ ih => exact P.compact.union ih

theorem GeoChain.ordered {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} {K : Set ℝ} {n : ℕ} (C : GeoChain z a b K n) :
    K ⊆ Icc a b ∧ a ∈ K ∧ b ∈ K := by
  induction C with
  | single P => exact ⟨P.ordered,P.first,P.last⟩
  | @cons a b c d K n P hbc hg T ih =>
    have hab : a ≤ b := (P.ordered P.first).2
    have hcd : c ≤ d := (ih.1 ih.2.1).2
    refine ⟨?_,Or.inl P.first,Or.inr ih.2.2⟩
    intro x hx
    rcases hx with hx|hx
    · exact ⟨(P.ordered hx).1,(P.ordered hx).2.trans (hbc.trans hcd)⟩
    · exact ⟨hab.trans (hbc.trans (ih.1 hx).1),(ih.1 hx).2⟩

/-- Prefix crop of the full ordered geometric chain at an actual retained
input. The number of straight pieces cannot grow. -/
theorem GeoChain.prefix {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} {K : Set ℝ} {n : ℕ} (C : GeoChain z a b K n) :
    ∀ c ∈ K, ∃ m ≤ n, GeoChain z a c (K ∩ Iic c) m := by
  induction C with
  | single P =>
    intro c hc
    let Q := P.clip P.first hc (P.ordered hc).1
    refine ⟨1,le_rfl,?_⟩
    have he : Q.domain = P.domain ∩ Iic c := by
      ext x; simp only [Q,GeoPiece.clip,mem_inter_iff,mem_Icc,mem_Iic]
      constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      · exact fun h => ⟨h.1,(P.ordered h.1).1,h.2⟩
    rw [←he]; exact .single Q
  | @cons a b c d K n P hbc hg T ih =>
    intro r hr
    by_cases hrK : r ∈ K
    · obtain ⟨m,hm,T'⟩ := ih r hrK
      refine ⟨m+1,Nat.succ_le_succ hm,?_⟩
      have he : (P.domain ∪ K) ∩ Iic r = P.domain ∪ (K ∩ Iic r) := by
        ext x
        constructor
        · rintro ⟨(hx|hx),hxr⟩
          · exact Or.inl hx
          · exact Or.inr ⟨hx,hxr⟩
        · rintro (hx|hx)
          · exact ⟨Or.inl hx,(P.ordered hx).2.trans (hbc.trans (T.ordered.1 hrK).1)⟩
          · exact ⟨Or.inr hx.1,hx.2⟩
      rw [he]; exact .cons P hbc hg T'
    · have hrP : r ∈ P.domain := hr.resolve_right hrK
      let Q := P.clip P.first hrP (P.ordered hrP).1
      refine ⟨1,by omega,?_⟩
      have he : (P.domain ∪ K) ∩ Iic r = Q.domain := by
        ext x
        constructor
        · rintro ⟨(hx|hx),hxr⟩
          · exact ⟨hx,(P.ordered hx).1,hxr⟩
          · have hcr := (T.ordered.1 hx).1.trans hxr
            have hrc := (P.ordered hrP).2.trans hbc
            have e := le_antisymm hrc hcr
            exact False.elim (hrK (e ▸ T.ordered.2.1))
        · intro hx
          exact ⟨Or.inl hx.1,hx.2.2⟩
      rw [he]; exact .single Q

/-- A new primitive can be appended to a retained prefix at a skipped
original-input gap whose two exact states agree. -/
theorem GeoChain.append {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b c d : ℝ} {K : Set ℝ} {n : ℕ}
    (C : GeoChain z a b K n) (Q : GeoPiece z c d)
    (hbc : b ≤ c) (hg : z b = z c) :
    GeoChain z a d (K ∪ Q.domain) (n+1) := by
  induction C with
  | single P => exact .cons P hbc hg (.single Q)
  | @cons a b t u K n P hbt hge T ih =>
    rw [union_assoc]
    exact .cons P hbt hge (ih hbc hg)

/-- Exact geometric representation for each actual stack push. The source
of every retained point remains its original-input parameter, not an
auxiliary reparametrization. -/
theorem GeoChain.push {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a u v : ℝ} {K : Set ℝ} {n : ℕ}
    (C : GeoChain z a u K n) (Q : GeoPiece z u v)
    {c d : ℝ} (hc : c ∈ K) (hd : d ∈ Q.domain) (he : z c = z d) :
    ∃ m ≤ n+1, GeoChain z a v (trimTrace K Q.domain c d) m := by
  obtain ⟨m,hm,P⟩ := C.prefix c hc
  let R := Q.clip hd Q.last (Q.ordered hd).2
  have hcd : c ≤ d := (C.ordered.1 hc).2.trans (Q.ordered hd).1
  have H := P.append R hcd he
  have hr : R.domain = Q.domain ∩ Ici d := by
    ext x
    constructor
    · intro hx; exact ⟨hx.1,hx.2.1⟩
    · intro hx; exact ⟨hx.1,hx.2,(Q.ordered hx.1).2⟩
  exact ⟨m+1,Nat.succ_le_succ hm,by simpa only [hr,trimTrace] using H⟩


/-- An affine trace's scalar coordinate can be shifted and positively
rescaled without losing its filling or monotone traversal properties. -/
def GeoPiece.reparam {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} (P : GeoPiece z a b)
    (p v : E) (r s : ℝ) (hs : 0 ≤ s)
    (hp : P.base = p + r • v) (hv : P.dir = s • v) :
    GeoPiece z a b where
  domain := P.domain
  compact := P.compact
  ordered := P.ordered
  first := P.first
  last := P.last
  τ := fun x => r+s*P.τ x
  base := p
  dir := v
  mono := by
    intro x hx y hy hxy
    exact add_le_add_left (mul_le_mul_of_nonneg_left (P.mono hx hy hxy) hs) r
  filled := by
    intro x hx y hy hxy t ht
    by_cases h : s = 0
    · have ht' : t = r := by rcases ht with ⟨h1,h2⟩; simp [h] at h1 h2; linarith
      exact ⟨x,⟨hx,le_rfl,hxy⟩,by simp [h,ht']⟩
    · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
      have ht' : (t-r)/s ∈ Icc (P.τ x) (P.τ y) :=
        ⟨(le_div_iff₀ hsp).2 (by linarith [ht.1]),
         (div_le_iff₀ hsp).2 (by linarith [ht.2])⟩
      obtain ⟨k,hk,he⟩ := P.filled x hx y hy hxy _ ht'
      exact ⟨k,hk,by dsimp; rw [he]; field_simp [h]; ring⟩
  affine := by
    intro x hx
    rw [P.affine x hx,hp,hv]
    simp [add_smul,smul_smul,mul_comm,add_assoc]

/-- A constant piece (possibly spanning an old collapsed gap) can be
expressed on any affine supporting line containing its value. -/
def GeoPiece.constant_on {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} (P : GeoPiece z a b)
    (p v : E) (r : ℝ) (h : ∀ x ∈ P.domain, z x = p + r • v) : GeoPiece z a b where
  domain := P.domain
  compact := P.compact
  ordered := P.ordered
  first := P.first
  last := P.last
  τ := fun _ => r
  base := p
  dir := v
  mono := by intro x hx y hy hxy; exact le_rfl
  filled := by
    intro x hx y hy hxy t ht
    exact ⟨x,⟨hx,le_rfl,hxy⟩,le_antisymm ht.1 ht.2⟩
  affine := h

/-- When two consecutive pieces share the same oriented parameter line
and coordinate at their seam, their whole union is a single piece. -/
def GeoPiece.merge_aligned {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b c d : ℝ} (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hbc : b ≤ c) (hp : P.base = Q.base) (hv : P.dir = Q.dir)
    (he : P.τ b = Q.τ c) : GeoPiece z a d := by
  classical
  let τ := fun x => if x ∈ P.domain then P.τ x else Q.τ x
  have hP : ∀ x ∈ P.domain, τ x = P.τ x := by intro x hx; simp [τ,hx]
  have hQ : ∀ x ∈ Q.domain, τ x = Q.τ x := by
    intro x hx
    by_cases h : x ∈ P.domain
    · have hxb := (P.ordered h).2
      have hcx := (Q.ordered hx).1
      have h1 : x = b := le_antisymm hxb (hbc.trans hcx)
      have h2 : x = c := le_antisymm (hxb.trans hbc) hcx
      rw [hP x h,h1]
      calc P.τ b = Q.τ c := he
           _ = Q.τ b := congrArg Q.τ (h2.symm.trans h1)
    · simp [τ,h]
  have hmP : MonotoneOn τ P.domain := by
    intro x hx y hy hxy; rw [hP x hx,hP y hy]; exact P.mono hx hy hxy
  have hmQ : MonotoneOn τ Q.domain := by
    intro x hx y hy hxy; rw [hQ x hx,hQ y hy]; exact Q.mono hx hy hxy
  have hfP : FillsBetween τ P.domain := by
    intro x hx y hy hxy t ht
    rw [hP x hx,hP y hy] at ht
    obtain ⟨k,hk,he⟩ := P.filled x hx y hy hxy t ht
    exact ⟨k,hk,(hP k hk.1).trans he⟩
  have hfQ : FillsBetween τ Q.domain := by
    intro x hx y hy hxy t ht
    rw [hQ x hx,hQ y hy] at ht
    obtain ⟨k,hk,he⟩ := Q.filled x hx y hy hxy t ht
    exact ⟨k,hk,(hQ k hk.1).trans he⟩
  have HH := merge_affine_coordinates τ hbc P.last Q.first
    (fun _ h => (P.ordered h).2) (fun _ h => (Q.ordered h).1)
    hmP hmQ hfP hfQ (by rw [hP b P.last,hQ c Q.first,he])
  refine {
    domain := P.domain ∪ Q.domain
    compact := P.compact.union Q.compact
    ordered := ?_
    first := Or.inl P.first
    last := Or.inr Q.last
    τ := τ
    base := P.base
    dir := P.dir
    mono := HH.1
    filled := HH.2
    affine := ?_
  }
  · intro x hx
    rcases hx with hx | hx
    · exact ⟨(P.ordered hx).1,(P.ordered hx).2.trans (hbc.trans (Q.ordered Q.first).2)⟩
    · exact ⟨(P.ordered P.first).2.trans (hbc.trans (Q.ordered hx).1),(Q.ordered hx).2⟩
  · intro x hx
    rcases hx with hx | hx
    · rw [hP x hx]; exact P.affine x hx
    · rw [hQ x hx,hp,hv]; exact Q.affine x hx

theorem GeoPiece.constant_value {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} (P : GeoPiece z a b)
    (h : z a = z b) : ∀ x ∈ P.domain, z x = z a :=
  fun x hx => P.simple P.first P.last hx (P.ordered hx).1 (P.ordered hx).2 h

/-- Scalar uniqueness along a nondegenerate affine line. -/
theorem affine_parameter_inj {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p v : E} (hv : v ≠ 0) : Function.Injective (fun t : ℝ => p + t • v) := by
  intro t s h
  have he : t • v = s • v := add_left_cancel h
  have hd : (t-s) • v = 0 := by rw [sub_smul,he,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right hv)



/-- Distinct endpoint states force a nonzero support direction and a
strict increase of the monotone line coordinate on a piece. -/
theorem GeoPiece.nonconstant_coord {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b : ℝ} (P : GeoPiece z a b) (hne : z a ≠ z b) :
    P.dir ≠ 0 ∧ P.τ a < P.τ b := by
  have hd : P.dir ≠ 0 := by
    intro hd
    exact hne (by simp [P.affine a P.first,P.affine b P.last,hd])
  have hne' : P.τ a ≠ P.τ b := by
    intro h
    exact hne (by simp [P.affine a P.first,P.affine b P.last,h])
  exact ⟨hd,lt_of_le_of_ne (P.mono P.first P.last (P.ordered P.first).2) hne'⟩

/-- Once two nonconstant consecutive pieces are known to have collinear
support, no-return forbids the second from reversing direction. This is
why collinear coalescence preserves the order of surviving samples. -/
theorem GeoPiece.nonreversing_collinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b c d : ℝ} (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hbc : b ≤ c) (hg : z b = z c) (hn : NoReturn z (P.domain ∪ Q.domain))
    (hp : z a ≠ z b) (hq : z c ≠ z d)
    (r s : ℝ) (hb : Q.base = P.base + r • P.dir) (hd : Q.dir = s • P.dir) :
    0 ≤ s := by
  obtain ⟨hpv,hpt⟩ := P.nonconstant_coord hp
  obtain ⟨hqv,hqt⟩ := Q.nonconstant_coord hq
  have hQ (x : ℝ) (hx : x ∈ Q.domain) :
      z x = P.base + (r+s*Q.τ x) • P.dir := by
    rw [Q.affine x hx,hb,hd]
    simp [add_smul,smul_smul,mul_comm,add_assoc]
  have hseam : P.τ b = r+s*Q.τ c := by
    apply affine_parameter_inj (p := P.base) hpv
    change P.base + P.τ b • P.dir = P.base + (r+s*Q.τ c) • P.dir
    rw [←P.affine b P.last,←hQ c Q.first]; exact hg
  by_contra! hs
  have hqend : r+s*Q.τ d < P.τ b := by
    rw [hseam]
    linarith [mul_lt_mul_of_neg_left hqt hs]
  let t := (max (P.τ a) (r+s*Q.τ d) + P.τ b)/2
  have ht₁ : P.τ a ≤ t := by
    dsimp [t]
    have H := le_max_left (P.τ a) (r+s*Q.τ d)
    linarith
  have ht₂ : t < P.τ b := by
    dsimp [t]
    have H := max_lt hpt hqend
    linarith
  have htd : r+s*Q.τ d ≤ t := by
    dsimp [t]
    have H := le_max_right (P.τ a) (r+s*Q.τ d)
    linarith
  obtain ⟨x,hx,hxt⟩ := P.filled a P.first b P.last (P.ordered P.first).2
    t ⟨ht₁,ht₂.le⟩
  have hty : (t-r)/s ∈ Icc (Q.τ c) (Q.τ d) := by
    exact ⟨(le_div_iff_of_neg hs).2 (by linarith [ht₂.le,hseam]),
      (div_le_iff_of_neg hs).2 (by linarith)⟩
  obtain ⟨y,hy,hye⟩ := Q.filled c Q.first d Q.last (Q.ordered Q.first).2
    _ hty
  have hexy : z x = z y := by
    rw [P.affine x hx.1,hQ y hy.1,hxt,hye]
    have heq : r+s*((t-r)/s)=t := by field_simp [hs.ne] <;> ring
    rw [heq]
  have hbx : z b = z x := hn (Or.inl hx.1) (Or.inr hy.1) (Or.inl P.last)
    hx.2.2 (hbc.trans hy.2.1) hexy
  have : P.τ b = t := by
    apply affine_parameter_inj (p := P.base) hpv
    change P.base + P.τ b • P.dir = P.base + t • P.dir
    rw [←hxt,←P.affine b P.last,←P.affine x hx.1]; exact hbx
  exact (ne_of_lt ht₂) this.symm

/-- Merge consecutive pieces when one is constant or their affine
supporting lines agree. The domain equality includes original input holes. -/
theorem GeoPiece.merge_collinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ → E} {a b c d : ℝ} (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hbc : b ≤ c) (hg : z b = z c) (hn : NoReturn z (P.domain ∪ Q.domain))
    (h : z a = z b ∨ z c = z d ∨
      ∃ r s : ℝ, Q.base = P.base + r • P.dir ∧ Q.dir = s • P.dir) :
    ∃ R : GeoPiece z a d, R.domain = P.domain ∪ Q.domain ∧
      ((R.base=P.base ∧ R.dir=P.dir) ∨ (R.base=Q.base ∧ R.dir=Q.dir)) := by
  by_cases hp : z a = z b
  · let P' := P.constant_on Q.base Q.dir (Q.τ c) (fun x hx => by
      rw [←Q.affine c Q.first,←hg,←hp]; exact P.constant_value hp x hx)
    let R := P'.merge_aligned Q hbc rfl rfl rfl
    exact ⟨R,rfl,Or.inr ⟨rfl,rfl⟩⟩
  by_cases hq : z c = z d
  · let Q' := Q.constant_on P.base P.dir (P.τ b) (fun x hx => by
      rw [←P.affine b P.last,hg]; exact Q.constant_value hq x hx)
    let R := P.merge_aligned Q' hbc rfl rfl rfl
    exact ⟨R,rfl,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨r,s,hbase,hdir⟩ := (h.resolve_left hp).resolve_left hq
  have hs := P.nonreversing_collinear Q hbc hg hn hp hq r s hbase hdir
  let Q' := Q.reparam P.base P.dir r s hs hbase hdir
  have hpv := (P.nonconstant_coord hp).1
  have he : P.τ b = Q'.τ c := by
    apply affine_parameter_inj (p := P.base) hpv
    change P.base + P.τ b • P.dir = P.base + Q'.τ c • P.dir
    rw [←P.affine b P.last]; change z b = Q'.base + Q'.τ c • Q'.dir
    rw [←Q'.affine c Q'.first]; exact hg
  let R := P.merge_aligned Q' hbc rfl rfl he
  exact ⟨R,rfl,Or.inl ⟨rfl,rfl⟩⟩



/-- Whole-layer loop erasure with actual geometric witnesses, not just
an abstract domain satisfying no return. The output chain geometrically
represents all retained vertices and primitive image intervals. -/
theorem erase_geochunks_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E]
    (z : ℝ → E) (H : Set ℝ) (hz : Continuous z)
    (u : ℕ → ℝ) (n : ℕ)
    (D : ∀ j : ℕ, j<n → OrderedChunk z H (u j) (u (j+1)))
    (G : ∀ j : ℕ, j<n → GeoPiece z (u j) (u (j+1)))
    (hgeo : ∀ j (hj : j<n), (D j hj).domain = (G j hj).domain) :
    ∃ (S : TraceStack z H (u 0) (u n)) (m : ℕ),
      S.spans.length = n ∧ m ≤ n+1 ∧
      GeoChain z (u 0) (u n) S.domain m ∧
      S.original = {x | x = u 0 ∨ ∃ j, ∃ hj : j<n, x ∈ (D j hj).domain} := by
  induction n with
  | zero =>
    refine ⟨initialStack z H _,1,rfl,le_rfl,?_,?_⟩
    · exact .single (GeoPiece.point z _)
    · ext x; simp [initialStack]
  | succ n ih =>
    obtain ⟨S,m,hS,hm,hC,hO⟩ := ih
      (fun j hj => D j (Nat.lt_succ_of_lt hj))
      (fun j hj => G j (Nat.lt_succ_of_lt hj))
      (fun j hj => hgeo j (Nat.lt_succ_of_lt hj))
    let Dn := D n (Nat.lt_succ_self n)
    let Gn := G n (Nat.lt_succ_self n)
    have heq : Dn.domain = Gn.domain := hgeo n (Nat.lt_succ_self n)
    obtain ⟨c,d,T,hc,hd,hdom,hOr,hspan⟩ := S.push hz Dn
    have he : z c = z d := (T.span_ok (c,d) (by simp [hspan])).2
    have hd' : d ∈ Gn.domain := heq ▸ hd
    obtain ⟨m',hm',C'⟩ := hC.push Gn hc hd' he
    refine ⟨T,m',by simp [hspan,hS],by omega,?_,?_⟩
    · rw [hdom,heq]; exact C'
    · rw [hOr,hO]
      ext x
      simp only [mem_union,mem_setOf_eq]
      constructor
      · rintro ((h | ⟨j,hj,hM⟩) | hM)
        · exact Or.inl h
        · exact Or.inr ⟨j,Nat.lt_succ_of_lt hj,hM⟩
        · exact Or.inr ⟨n,Nat.lt_succ_self _,hM⟩
      · rintro (h | ⟨j,hj,hM⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact Or.inl (Or.inr ⟨j,h,hM⟩)
          · exact Or.inr hM

/-- On a sign-uniform subpiece of an old affine trace, both the exact
compact ReLU-image geometry and the ordered-chunk stack hypotheses hold. -/
theorem GeoPiece.uniform_relu {z g : ℝ → Fin 2 → ℝ} {a b u v : ℝ}
    (P : GeoPiece z a b) (H : Set ℝ)
    (hu : u ∈ P.domain) (hv : v ∈ P.domain) (huv : u ≤ v)
    (q w : Fin 2 → ℝ)
    (hg : ∀ x ∈ P.domain, g x = q + P.τ x • w)
    (hi : InjOn z (P.domain \ H))
    (hsign : ∀ i, GateUniform (fun x => q i + P.τ x*w i) (P.domain ∩ Icc u v)) :
    ∃ (Q : GeoPiece (fun x i => max (g x i) 0) u v)
      (C : OrderedChunk (fun x i => max (g x i) 0) H u v),
        Q.domain = P.domain ∩ Icc u v ∧ C.domain = Q.domain := by
  let P' := P.clip hu hv huv
  obtain ⟨q',w',hQW⟩ := relu_affine_on_uniform q w P.τ P'.domain hsign
  let Q : GeoPiece (fun x i => max (g x i) 0) u v := {
    domain := P'.domain
    compact := P'.compact
    ordered := P'.ordered
    first := P'.first
    last := P'.last
    τ := P'.τ
    base := q'
    dir := w'
    mono := P'.mono
    filled := P'.filled
    affine := by
      intro x hx
      have hx' : x ∈ P.domain := hx.1
      rw [hg x hx']
      exact hQW x hx
  }
  obtain ⟨C,hC⟩ := make_relu_chunk z g P.τ P.domain H P.base P.dir q w u v
    P.compact hu hv huv P.mono P.affine hg hi hsign
  exact ⟨Q,C,rfl,hC⟩



/-- Combine one actual stack update with its exact affine-chain witness. -/
theorem TraceStack.push_geom {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E]
    {z : ℝ → E} {H : Set ℝ} {a b c : ℝ} {n : ℕ}
    (hz : Continuous z) (S : TraceStack z H a b)
    (C : GeoChain z a b S.domain n)
    (D : OrderedChunk z H b c) (G : GeoPiece z b c)
    (hgeo : D.domain = G.domain) :
    ∃ (T : TraceStack z H a c) (m : ℕ),
      T.original = S.original ∪ D.domain ∧ T.spans.length = S.spans.length+1 ∧
      m ≤ n+1 ∧ GeoChain z a c T.domain m := by
  obtain ⟨p,q,T,hp,hq,hdom,hOr,hsp⟩ := S.push hz D
  have he := (T.span_ok (p,q) (by simp [hsp])).2
  have hq' : q ∈ G.domain := hgeo ▸ hq
  obtain ⟨m,hm,Hchain⟩ := C.push G hp hq' he
  exact ⟨T,m,hOr,by simp [hsp],hm,by rw [hdom,hgeo]; exact Hchain⟩

/-- Process all (at most three) affine image pieces of a single old edge. -/
theorem GeoPiece.push_relu {z g : ℝ → Fin 2 → ℝ} {H : Set ℝ}
    {a b s : ℝ} {n : ℕ} (P : GeoPiece z a b)
    (hw : Continuous (fun x i => max (g x i) 0))
    (S : TraceStack (fun x i => max (g x i) 0) H s a)
    (C : GeoChain (fun x i => max (g x i) 0) s a S.domain n)
    (q w : Fin 2 → ℝ)
    (hg : ∀ x ∈ P.domain, g x = q + P.τ x • w)
    (hi : InjOn z (P.domain \ H)) :
    ∃ (T : TraceStack (fun x i => max (g x i) 0) H s b) (m : ℕ),
      T.original = S.original ∪ P.domain ∧ T.spans.length = S.spans.length+3 ∧
      m ≤ n+3 ∧ GeoChain (fun x i => max (g x i) 0) s b T.domain m := by
  let g₀ := fun x => q 0 + P.τ x*w 0
  let g₁ := fun x => q 1 + P.τ x*w 1
  obtain ⟨r,hr,h0,h0'⟩ : ∃ r ∈ P.domain, GateUniform g₀ (P.domain ∩ Iic r) ∧
      GateUniform g₀ (P.domain ∩ Ici r) := by
    simpa only [g₀,mul_comm] using affine_trace_gate_cut P.τ P.domain a b
      (q 0) (w 0) P.ordered P.first P.last P.mono P.filled
  obtain ⟨t,ht,h1,h1'⟩ : ∃ t ∈ P.domain, GateUniform g₁ (P.domain ∩ Iic t) ∧
      GateUniform g₁ (P.domain ∩ Ici t) := by
    simpa only [g₁,mul_comm] using affine_trace_gate_cut P.τ P.domain a b
      (q 1) (w 1) P.ordered P.first P.last P.mono P.filled
  obtain ⟨c,hc,d,hd,hac,hcd,hdb,hleft,hmiddle,hright⟩ :=
    two_gate_split P.ordered hr ht h0 h0' h1 h1'
  have hall {U : Set ℝ} (h₀ : GateUniform g₀ U) (h₁ : GateUniform g₁ U) :
      ∀ i : Fin 2, GateUniform (fun x => q i+P.τ x*w i) U := by
    intro i; fin_cases i
    · exact h₀
    · exact h₁
  obtain ⟨G₁,D₁,hG₁,hD₁⟩ := P.uniform_relu H P.first hc hac q w hg hi
    (hall hleft.1 hleft.2)
  obtain ⟨G₂,D₂,hG₂,hD₂⟩ := P.uniform_relu H hc hd hcd q w hg hi
    (hall hmiddle.1 hmiddle.2)
  obtain ⟨G₃,D₃,hG₃,hD₃⟩ := P.uniform_relu H hd P.last hdb q w hg hi
    (hall hright.1 hright.2)
  obtain ⟨S₁,n₁,hO₁,hN₁,hm₁,hC₁⟩ := S.push_geom hw C D₁ G₁ hD₁
  obtain ⟨S₂,n₂,hO₂,hN₂,hm₂,hC₂⟩ := S₁.push_geom hw hC₁ D₂ G₂ hD₂
  obtain ⟨S₃,n₃,hO₃,hN₃,hm₃,hC₃⟩ := S₂.push_geom hw hC₂ D₃ G₃ hD₃
  refine ⟨S₃,n₃,?_,by omega,by omega,hC₃⟩
  rw [hO₃,hO₂,hO₁,hD₁,hD₂,hD₃,hG₁,hG₂,hG₃]
  ext x
  simp only [mem_union,mem_inter_iff,mem_Icc]
  constructor
  · rintro (((h|h)|h)|h)
    · exact Or.inl h
    · exact Or.inr h.1
    · exact Or.inr h.1
    · exact Or.inr h.1
  · rintro (h|h)
    · exact Or.inl (Or.inl (Or.inl h))
    · have hxa := (P.ordered h).1
      have hxb := (P.ordered h).2
      by_cases hxc : x ≤ c
      · exact Or.inl (Or.inl (Or.inr ⟨h,hxa,hxc⟩))
      by_cases hxd : x ≤ d
      · exact Or.inl (Or.inr ⟨h,le_of_not_ge hxc,hxd⟩)
      · exact Or.inr ⟨h,le_of_not_ge hxd,hxb⟩

/-- A previous gap carries its two original endpoint representatives, with
unchanged exact state across later layers. Such a geometrically constant
chunk needs no unrecorded interior parameter. -/
def GeoPiece.gap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℝ → E) {a b : ℝ} (hab : a ≤ b) (h : z a = z b) : GeoPiece z a b where
  domain := {a,b}
  compact := isCompact_singleton.insert a
  ordered := by
    intro x hx
    rcases hx with h | h
    · rw [mem_singleton_iff.mp h]; exact ⟨le_rfl,hab⟩
    · rw [mem_singleton_iff.mp h]; exact ⟨hab,le_rfl⟩
  first := Or.inl rfl
  last := Or.inr rfl
  τ := fun _ => 0
  base := z a
  dir := 0
  mono := by intro x hx y hy hxy; exact le_rfl
  filled := by intro x hx y hy hxy t ht; exact ⟨x,⟨hx,le_rfl,hxy⟩,le_antisymm ht.1 ht.2⟩
  affine := by
    intro x hx; rcases hx with hx|hx
    · simp [mem_singleton_iff.mp hx]
    · simp [mem_singleton_iff.mp hx,h]

def GeoPiece.gapChunk {E : Type*} [AddCommGroup E] [Module ℝ E]
    (z : ℝ → E) (H : Set ℝ) {a b : ℝ} (hab : a ≤ b) (h : z a = z b) :
    OrderedChunk z H a b where
  domain := (GeoPiece.gap z hab h).domain
  compact := (GeoPiece.gap z hab h).compact
  ordered := (GeoPiece.gap z hab h).ordered
  first := (GeoPiece.gap z hab h).first
  last := (GeoPiece.gap z hab h).last
  simple := (GeoPiece.gap z hab h).simple
  inj_or_constant := Or.inr fun x hx y hy =>
    ((GeoPiece.gap z hab h).constant_value h x hx).trans
      ((GeoPiece.gap z hab h).constant_value h y hy).symm

/-- Explicit planar affine layer in coordinate form. -/
def gateTwo (A : Fin 2 → Fin 2 → ℝ) (bias : Fin 2 → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => bias i + A i 0 * x 0 + A i 1 * x 1

def reluTwo (A : Fin 2 → Fin 2 → ℝ) (bias : Fin 2 → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => max (gateTwo A bias x i) 0

theorem gateTwo_affine_on {z : ℝ → Fin 2 → ℝ} {a b : ℝ} (P : GeoPiece z a b)
    (A : Fin 2 → Fin 2 → ℝ) (bias : Fin 2 → ℝ) :
    ∀ x ∈ P.domain, gateTwo A bias (z x) =
      gateTwo A bias P.base + P.τ x • gateTwo A 0 P.dir := by
  intro x hx
  rw [P.affine x hx]
  funext i
  simp [gateTwo,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Apply one planar ReLU layer to every affine piece of an existing
geometric chain then erase loops. A skipped input gap is processed as
one constant chunk; this generous bound costs at most four charges per
old geometric edge, still quadratic once the edges are coalesced. -/
theorem GeoChain.map_push {z : ℝ → Fin 2 → ℝ} {a b : ℝ}
    {K H : Set ℝ} {n : ℕ} (C : GeoChain z a b K n)
    (A : Fin 2 → Fin 2 → ℝ) (bias : Fin 2 → ℝ)
    (hz : Continuous (fun x => reluTwo A bias (z x)))
    (hi : InjOn z (K \ H)) :
    ∀ {s : ℝ} (S : TraceStack (fun x => reluTwo A bias (z x)) H s a)
      {m : ℕ} (G : GeoChain (fun x => reluTwo A bias (z x)) s a S.domain m),
      ∃ (T : TraceStack (fun x => reluTwo A bias (z x)) H s b) (m' : ℕ),
        T.original = S.original ∪ K ∧ T.spans.length ≤ S.spans.length+4*n ∧
        m' ≤ m+4*n ∧ GeoChain (fun x => reluTwo A bias (z x)) s b T.domain m' := by
  let w := fun x => reluTwo A bias (z x)
  induction C with
  | single P =>
    intro s S m G
    obtain ⟨T,n',hO,hN,hm,hG⟩ := P.push_relu hz S G
      (gateTwo A bias P.base) (gateTwo A 0 P.dir) (gateTwo_affine_on P A bias) hi
    exact ⟨T,n',hO,by omega,by omega,hG⟩
  | @cons a b c d K n P hbc hglue C ih =>
    intro s S m G
    have hiP : InjOn z (P.domain \ H) := hi.mono (by
      intro x hx; exact ⟨Or.inl hx.1,hx.2⟩)
    have hiK : InjOn z (K \ H) := hi.mono (by
      intro x hx; exact ⟨Or.inr hx.1,hx.2⟩)
    obtain ⟨S₁,m₁,hO₁,hN₁,hm₁,hG₁⟩ := P.push_relu hz S G
      (gateTwo A bias P.base) (gateTwo A 0 P.dir) (gateTwo_affine_on P A bias) hiP
    have hg : w b = w c := congrArg (reluTwo A bias) hglue
    let Q := GeoPiece.gap w hbc hg
    let D := GeoPiece.gapChunk w H hbc hg
    obtain ⟨S₂,m₂,hO₂,hN₂,hm₂,hG₂⟩ := S₁.push_geom hz hG₁ D Q rfl
    obtain ⟨S₃,m₃,hO₃,hN₃,hm₃,hG₃⟩ := ih hiK S₂ hG₂
    refine ⟨S₃,m₃,?_,by omega,by omega,hG₃⟩
    have hD : D.domain = {b,c} := rfl
    rw [hO₃,hO₂,hO₁,hD]
    ext x
    simp only [mem_union,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro (((h|h)|(h|h))|h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl (h.symm ▸ P.last))
      · exact Or.inr (Or.inr (h.symm ▸ C.ordered.2.1))
      · exact Or.inr (Or.inr h)
    · rintro (h|(h|h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h

/-- Layer induction can start from a singleton stack representing the
first true state. The retained domain geometrically traces a piecewise
linear no-return arc with a complete original-input erasure list. -/
theorem GeoChain.map_layer {z : ℝ → Fin 2 → ℝ} {a b : ℝ}
    {K H : Set ℝ} {n : ℕ} (C : GeoChain z a b K n)
    (A : Fin 2 → Fin 2 → ℝ) (bias : Fin 2 → ℝ)
    (hz : Continuous (fun x => reluTwo A bias (z x)))
    (hi : InjOn z (K \ H)) :
    ∃ (T : TraceStack (fun x => reluTwo A bias (z x)) H a b) (m' : ℕ),
      T.original = K ∧ T.spans.length ≤ 4*n ∧
      m' ≤ 1+4*n ∧ GeoChain (fun x => reluTwo A bias (z x)) a b T.domain m' := by
  let w := fun x => reluTwo A bias (z x)
  let S := initialStack w H a
  have G : GeoChain w a a S.domain 1 := .single (GeoPiece.point w a)
  obtain ⟨T,m',hO,hN,hm,hG⟩ := C.map_push A bias hz hi S G
  refine ⟨T,m',?_,by simpa [S,initialStack] using hN,hm,hG⟩
  rw [hO]
  exact union_eq_right.mpr (singleton_subset_iff.mpr C.ordered.2.1)


end CWL
#print axioms CWL.GeoChain.prefix
#print axioms CWL.GeoChain.push

#print axioms CWL.GeoPiece.reparam
#print axioms CWL.GeoPiece.merge_aligned

#print axioms CWL.GeoPiece.nonreversing_collinear
#print axioms CWL.GeoPiece.merge_collinear

#print axioms CWL.erase_geochunks_fin
#print axioms CWL.GeoPiece.uniform_relu

#print axioms CWL.TraceStack.push_geom
#print axioms CWL.GeoChain.map_push
#print axioms CWL.GeoChain.map_layer
