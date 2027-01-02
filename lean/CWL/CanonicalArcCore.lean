import CWL.ReducedArc
import CWL.CornerBudget
import CWL.SegmentContact
import CWL.FiniteLineCover

noncomputable section
open Set
open CW4
open CWL.Geometry
namespace CWL

/-- Every point of the straight image segment is a true retained state.
This is stronger than the claim that endpoints alone lie on some line. -/
theorem GeoPiece.interpolated_state {z : ℝ → V 2} {a b : ℝ}
    (P : GeoPiece z a b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ P.domain, z x = z a + t • (z b-z a) := by
  have hτ : P.τ a ≤ P.τ b := P.mono P.first P.last (P.ordered P.first).2
  let r := P.τ a + t*(P.τ b-P.τ a)
  have hr : r ∈ Icc (P.τ a) (P.τ b) := by
    constructor
    · dsimp [r]; nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hτ)]
    · dsimp [r]; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hτ)]
  obtain ⟨x,hx,he⟩ := P.filled a P.first b P.last (P.ordered P.first).2 r hr
  refine ⟨x,hx.1,?_⟩
  rw [P.affine x hx.1,P.affine a P.first,P.affine b P.last,he]
  funext j
  simp [r,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Nonproportional oriented directions imply a genuine turn for the
actual endpoint secants of the two nonconstant pieces. -/
theorem GeoPiece.secant_cross_ne {z : ℝ → V 2} {a b c d : ℝ}
    (P : GeoPiece z a b) (Q : GeoPiece z c d)
    (hp : z a ≠ z b) (hq : z c ≠ z d)
    (hdir : ¬ ∃ r : ℝ, Q.dir = r • P.dir) :
    cross (z b-z a) (z d-z c) ≠ 0 := by
  have hpv := (P.nonconstant_coord hp).1
  have hpτ := (P.nonconstant_coord hp).2
  have hqτ := (Q.nonconstant_coord hq).2
  have heP : z b-z a = (P.τ b-P.τ a) • P.dir := by
    rw [P.affine b P.last,P.affine a P.first,sub_smul]; abel
  have heQ : z d-z c = (Q.τ d-Q.τ c) • Q.dir := by
    rw [Q.affine d Q.last,Q.affine c Q.first,sub_smul]; abel
  have hc : cross ((P.τ b-P.τ a) • P.dir) ((Q.τ d-Q.τ c) • Q.dir) =
      (P.τ b-P.τ a)*(Q.τ d-Q.τ c)*cross P.dir Q.dir := by
    simp only [cross,Pi.smul_apply,smul_eq_mul]; ring
  intro he
  rw [heP,heQ,hc] at he
  have h0 : cross P.dir Q.dir = 0 :=
    (mul_eq_zero.mp he).resolve_left (mul_ne_zero (sub_ne_zero.mpr hpτ.ne.symm)
      (sub_ne_zero.mpr hqτ.ne.symm))
  let ep : Wire 2 := ⟨0,P.dir⟩
  let eq : Wire 2 := ⟨0,Q.dir⟩
  have hd : crossDen eq ep = 0 := by
    simp only [crossDen,ep,eq,cross] at h0 ⊢
    nlinarith
  exact hdir (parallel_direction (e := eq) (f := ep) hpv hd)

/-- The finite-line-cover implication proved separately by a finite
pigeonhole argument on evenly spaced points of a nonconstant segment.
This is an intermediate implication, not a hypothesis of the final
approximation theorem. -/
def SegmentCoverToCarrier : Prop :=
  ∀ (ws : List (Wire 2)) (p q : V 2), p ≠ q →
    (∀ t ∈ Icc (0:ℝ) 1, Covers ws (p+t • (q-p))) →
    commonCarrier ws p q

theorem canonical_corner_test (hseg : SegmentCoverToCarrier)
    {z : ℝ → V 2} {K : Set ℝ} (ws : List (Wire 2))
    (hcov : ∀ x ∈ K, Covers ws (z x)) :
    CornerTest z K (turnCandidates ws).toFinset := by
  classical
  intro a b c d P Q hP hQ hglue hnonP hnonQ hdir
  have hcP : commonCarrier ws (z a) (z b) := hseg ws _ _ hnonP (by
    intro t ht
    obtain ⟨x,hx,hxe⟩ := P.interpolated_state t ht
    rw [←hxe]; exact hcov x (hP hx))
  have hcQ : commonCarrier ws (z c) (z d) := hseg ws _ _ hnonQ (by
    intro t ht
    obtain ⟨x,hx,hxe⟩ := Q.interpolated_state t ht
    rw [←hxe]; exact hcov x (hQ hx))
  obtain ⟨e,he,r,s,ha,hb⟩ := hcP
  obtain ⟨f,hf,t,u,hc,hd⟩ := hcQ
  apply List.mem_toFinset.mpr
  apply turn_mem_candidates
  refine ⟨e,he,f,hf,r,s,t,u,hb,hglue.trans hc,?_⟩
  rw [←ha,←hd]
  simpa only [←hglue] using P.secant_cross_ne Q hnonP hnonQ hdir

theorem canonical_coalescence_of_segment (hseg : SegmentCoverToCarrier)
    {z : ℝ → V 2} {K : Set ℝ} {n : ℕ} (ws : List (Wire 2))
    (C : GeoChain z 0 1 K n) (hn : NoReturn z K) (he : z 0 ≠ z 1)
    (hcov : ∀ x ∈ K, Covers ws (z x)) :
    ∃ m ≤ ws.length^2+1, GeoChain z 0 1 K m := by
  classical
  obtain ⟨f,P,m,hm,T⟩ := C.reduce hn
  have H := T.edge_count hn _ (canonical_corner_test hseg ws hcov)
  refine ⟨m,?_,T.chain⟩
  exact H.trans (Nat.succ_le_succ ((List.toFinset_card_le _).trans_eq (turnCandidates_length ws)))

/-- The intermediate segment-cover implication is discharged by its
machine-checked finite pigeonhole proof. -/
theorem segmentCoverToCarrier_proved : SegmentCoverToCarrier := by
  intro ws p q hne hcov
  apply finite_line_cover_segment ws p q hne
  intro t ht
  obtain ⟨w,hw,r,hr⟩ := hcov t ht
  refine ⟨w,hw,r,?_⟩
  rw [hr]
  funext j
  simp [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Actual finite-arrangement maximal-edge bound, with no unproved
geometric premise. -/
theorem canonical_coalescence
    {z : ℝ → V 2} {K : Set ℝ} {n : ℕ} (ws : List (Wire 2))
    (C : GeoChain z 0 1 K n) (hn : NoReturn z K) (he : z 0 ≠ z 1)
    (hcov : ∀ x ∈ K, Covers ws (z x)) :
    ∃ m ≤ ws.length^2+1, GeoChain z 0 1 K m :=
  canonical_coalescence_of_segment segmentCoverToCarrier_proved ws C hn he hcov

end CWL
#print axioms CWL.GeoPiece.interpolated_state
#print axioms CWL.GeoPiece.secant_cross_ne
#print axioms CWL.canonical_coalescence_of_segment

#print axioms CWL.segmentCoverToCarrier_proved
#print axioms CWL.canonical_coalescence
