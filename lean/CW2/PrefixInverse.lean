import CW2.MatchedPrefix
import CW2.MatchedInverse

noncomputable section
namespace CW2.Matched
open CW2.Stability

/-- A completed matched prefix gives an actual inverse word of exactly the
original number of corners, uniformly recovering the prescribed graph shear
on bounded physical strips. No differentiability at bend points is assumed. -/
theorem inverse_from_prefix {α : ℝ} (ha : 0 < α) (hb : α < 1)
    {N : ℕ} {g : Grid N} (R : Reference α g) {G : ℝ→ℝ} {s b : ℕ→ℝ}
    (P : Prefix R G s b N) (M : ℝ) (hM : 0 ≤ M) (τ : ℝ) (hτ : 0 < τ) :
    ∃ r>0, ∀ ε, 0 < ε → ε < r → ∃ U : Reversible α, U.cost=N ∧
      U.F=planEval α (initialAlt R.A (s 0) (b 0) ε) (P.fs.map fun f => f ε) ∧
      ∀ X∈g.domain, ∀ y, |y|≤M →
        dist (U.I (planEval α R.A R.bs (X,ε*y))) (X,ε*(y+G X)) ≤ ε*τ := by
  let A := initialAlt R.A (s 0) (b 0)
  have hA0 : A 0=R.A := initialAlt_zero ..
  have hAε (ε : ℝ) : (A ε).det≠0 := by
    dsimp [A]; rw [initialAlt_det,R.area]; norm_num
  have hTake : R.bs.take N=R.bs := List.take_of_length_le (by rw [R.length])
  have hfs : P.fs.map (fun f => f 0)=R.bs := P.fs_zero.trans hTake
  have hlen : P.fs.length=N := by
    have h := congrArg List.length hfs
    simpa [R.length] using h
  have hvout : ∀ f∈P.fs,ContinuousAt (fun t => (f t).vout) 0 := by
    intro f hf
    have he : (fun t => (f t).vout)=(fun _ : ℝ => (f 0).vout) := by
      funext ε; exact (P.fixed f hf ε).2.1
    rw [he]; exact continuousAt_const
  have hdet : ∀ f∈P.fs,det2 (f 0).vin (f 0).vout≠0 :=
    P.dets 0 (by simpa using P.rad_pos)
  have hgeo : ∃ r>0, ∀ ε, 0 < ε → ε < r →
      (A ε).det≠0 ∧ ∀ f∈P.fs,det2 (f ε).vin (f ε).vout≠0 := by
    exact ⟨P.radius,P.rad_pos,fun ε he hr => ⟨hAε ε,P.dets ε (by rwa [abs_of_pos he])⟩⟩
  have hcenter : ∃ r>0, ∀ ε, 0 < ε → ε < r → ∀ X∈Set.Icc 0 (g.v (N+1)),
      planEval α (A ε) (P.fs.map fun f => f ε) (X,ε*G X)=
        planEval α (A 0) (P.fs.map fun f => f 0) (X,0) := by
    refine ⟨P.radius,P.rad_pos,?_⟩
    intro ε he hr X hX
    have hh := P.matched ε (by rwa [abs_of_pos he]) X hX hX.2
    rw [hA0,hfs]
    simpa only [familyPath,graph,Reference.path,hTake,A] using hh
  have hbase : ∀ δ>0, ∃ r>0, ∀ ε, 0 < ε → ε < r → ∀ X∈Set.Icc 0 (g.v (N+1)),
      matchedBases α δ (P.fs.map (layerPair α ε)) ((A 0).run (X,0)) ((A ε).run (X,ε*G X)) := by
    intro δ hd
    obtain ⟨r,hr,_,hh⟩ := P.aligned δ hd
    refine ⟨r,hr,?_⟩
    intro ε he hε X hX
    rw [hA0]
    exact hh ε (by rwa [abs_of_pos he]) X hX
  obtain ⟨r,hr,herr⟩ := matched_plan_inverse_error ha hb A P.fs G
    (initialAlt_cont ..).linearContinuous (hAε 0) P.vin_cont hvout hdet hgeo hcenter hbase M hM τ hτ
  refine ⟨min r P.radius,lt_min hr P.rad_pos,?_⟩
  intro ε he hε
  have hdetε : ∀ c∈P.fs.map (fun f => f ε),det2 c.vin c.vout≠0 := by
    intro c hc
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hc
    exact P.dets ε (by rw [abs_of_pos he]; exact hε.trans_le (min_le_right _ _)) f hf
  let U := planReversible ha hb (A ε) (P.fs.map fun f => f ε) (hAε ε) hdetε
  refine ⟨U,?_,planReversible_F ..,?_⟩
  · rw [show U.cost=(P.fs.map (fun f => f ε)).length from planReversible_cost ..,List.length_map,hlen]
  · intro X hX y hy
    have hh := herr ε he (hε.trans_le (min_le_left _ _)) X hX y hy
    rw [hA0,hfs] at hh
    rw [show U.I=planInv α (A ε) (P.fs.map fun f => f ε) from planReversible_I ..]
    exact hh

end CW2.Matched
