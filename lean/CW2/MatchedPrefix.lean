import CW2.MatchedGrid
import CW2.AffineFamily
import CW2.BendStability

noncomputable section
namespace CW2.Matched
open CW2.Stability

/-- The unperturbed corner word on the specified common grid.
The geometric conditions are exactly those proved by Recorded.bend. -/
structure Reference (α : ℝ) {N : ℕ} (g : Grid N) where
  A : Affine
  bs : List Bend
  length : bs.length=N
  area : A.det = -1
  cuts : ∀ k (hk : k<bs.length), let b := bs[k]
    b.time=g.v (k+1) ∧ det2 b.vin b.vout≠0 ∧
    (∀ X∈Set.Ico 0 b.time, planEval α A (bs.take k) (X,0)∈pastZone α b.center b.vin b.vout) ∧
    (∀ X≥b.time, planEval α A (bs.take k) (X,0)=rayAt b.center b.vin b.time X)

def Reference.path {α : ℝ} {N : ℕ} {g : Grid N} (R : Reference α g) (k : ℕ) (X : ℝ) : Point :=
  planEval α R.A (R.bs.take k) (X,0)

def familyPath {α : ℝ} {N : ℕ} {g : Grid N} (R : Reference α g)
    (G : ℝ→ℝ) (s b : ℕ→ℝ) (fs : List (ℝ→Bend)) (ε X : ℝ) : Point :=
  planEval α (initialAlt R.A (s 0) (b 0) ε) (fs.map (fun f => f ε)) (graph G ε X)

theorem familyPath_zero {α : ℝ} {N : ℕ} {g : Grid N} (R : Reference α g)
    (G : ℝ→ℝ) (s b : ℕ→ℝ) (fs : List (ℝ→Bend)) (k : ℕ)
    (hfs : fs.map (fun f => f 0)=R.bs.take k) (X : ℝ) :
    familyPath R G s b fs 0 X=R.path k X := by
  simp [familyPath,hfs,graph_zero,Reference.path]

theorem familyPath_snoc {α : ℝ} {N : ℕ} {g : Grid N} (R : Reference α g)
    (G : ℝ→ℝ) (s b : ℕ→ℝ) (fs : List (ℝ→Bend)) (f : ℝ→Bend) (ε X : ℝ) :
    familyPath R G s b (fs++[f]) ε X=(f ε).run α (familyPath R G s b fs ε X) := by
  unfold familyPath
  rw [List.map_append,List.map_singleton,planEval_snoc]
  rfl

/-- The induction state contains only the actual finite corner families,
their verified alignment on the fixed cells, and the affine future branch.
It is constructed explicitly below. -/
structure Prefix {α : ℝ} {N : ℕ} {g : Grid N} (R : Reference α g)
    (G : ℝ→ℝ) (s b : ℕ→ℝ) (k : ℕ) where
  fs : List (ℝ→Bend)
  fs_zero : fs.map (fun f => f 0)=R.bs.take k
  vin_cont : ∀ f∈fs, ContinuousAt (fun ε => (f ε).vin) 0
  fixed : ∀ f∈fs, ∀ ε, (f ε).center=(f 0).center ∧ (f ε).vout=(f 0).vout ∧ (f ε).time=(f 0).time
  future : ℝ→Affine
  future_cont : ContAffine future
  radius : ℝ
  rad_pos : 0<radius
  dets : ∀ ε, |ε|<radius → ∀ f∈fs, det2 (f ε).vin (f ε).vout≠0
  path_cont : ∀ X, ContinuousAt (fun ε => familyPath R G s b fs ε X) 0
  cells : ∀ ε, |ε|<radius → OnCells g (familyPath R G s b fs ε)
  matched : ∀ ε, |ε|<radius → ∀ X∈g.domain, X≤g.v (k+1) →
    familyPath R G s b fs ε X=R.path k X
  tail : ∀ ε, |ε|<radius → ∀ X∈g.domain, g.v k≤X →
    familyPath R G s b fs ε X=(future ε).run (graph G ε X)
  aligned : ∀ d>0, ∃ r : ℝ, 0<r ∧ r≤radius ∧ ∀ ε, |ε|<r →
    ∀ X∈g.domain, matchedBases α d (fs.map (layerPair α ε))
      (R.A.run (X,0)) ((initialAlt R.A (s 0) (b 0) ε).run (graph G ε X))

theorem Prefix.zero {α : ℝ} {N : ℕ} {g : Grid N} (R : Reference α g)
    (G : ℝ→ℝ) (s b : ℕ→ℝ)
    (hG : ∀ i ≤ N, ∀ X∈Set.Icc (g.v i) (g.v (i+1)), G X=s i*X+b i) :
    Nonempty (Prefix R G s b 0) := by
  refine ⟨{ fs := []
            fs_zero := by simp
            vin_cont := by simp
            fixed := by simp
            future := initialAlt R.A (s 0) (b 0)
            future_cont := initialAlt_cont ..
            radius := 1
            rad_pos := zero_lt_one
            dets := by simp
            path_cont := ?_
            cells := ?_
            matched := ?_
            tail := ?_
            aligned := ?_ }⟩
  · intro X
    have hg : ContinuousAt (fun ε => graph G ε X) 0 := by unfold graph; fun_prop
    exact (initialAlt_cont R.A (s 0) (b 0)).run hg
  · intro ε _
    exact (graph_cells g G s b hG ε).affine (initialAlt R.A (s 0) (b 0) ε)
  · intro ε _ X hx hX
    change (initialAlt R.A (s 0) (b 0) ε).run (graph G ε X)=R.A.run (X,0)
    rw [initialAlt,Affine.run_after]
    have hh : G X=s 0*X+b 0 := hG 0 (Nat.zero_le N) X ⟨by rw [g.zero]; exact hx.1,hX⟩
    congr 1
    apply Prod.ext
    · simp [Affine.run,graph]
    · simp [Affine.run,graph,hh]
      ring
  · intro ε _ X _ _; rfl
  · intro d _
    exact ⟨1,zero_lt_one,le_rfl,by simp [matchedBases]⟩

/-- The incoming tangent in the perturbed future affine branch equals the
old tangent at ε=0. Use two distinct positions on the old live ray. -/
theorem tangent_eq_of_ray (A : Affine) (c v : Point) (t u : ℝ) (htu : t<u)
    (ht : A.run (t,0)=c) (hu : A.run (u,0)=rayAt c v t u) :
    A.linear (1,0)=v := by
  have he : pSub (A.run (u,0)) (A.run (t,0))=pScale (u-t) (A.linear (1,0)) := by
    apply Prod.ext <;> dsimp [Affine.run,Affine.linear,pSub,pScale] <;> ring
  rw [ht,hu,rayAt_sub] at he
  have hh1 := congrArg Prod.fst he
  have hh2 := congrArg Prod.snd he
  change (u-t)*v.1=(u-t)*(A.linear (1,0)).1 at hh1
  change (u-t)*v.2=(u-t)*(A.linear (1,0)).2 at hh2
  exact Prod.ext (mul_left_cancel₀ (sub_ne_zero.mpr htu.ne') hh1).symm
    (mul_left_cancel₀ (sub_ne_zero.mpr htu.ne') hh2).symm

theorem affine_graph_ray (A : Affine) (G : ℝ→ℝ) (ε s b t X : ℝ) (c : Point)
    (ht : G t=s*t+b) (hx : G X=s*X+b) (hc : A.run (graph G ε t)=c) :
    A.run (graph G ε X)=rayAt c (A.linear (1,ε*s)) t X := by
  rw [←hc]
  apply Prod.ext <;> dsimp [graph,Affine.run,rayAt,pAdd,pScale,Affine.linear] <;>
    simp only [ht,hx] <;> ring

end CW2.Matched
