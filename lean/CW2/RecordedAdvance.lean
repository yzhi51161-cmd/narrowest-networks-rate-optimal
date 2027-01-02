import CW2.DetourAdvance
import CW2.BendTrace

noncomputable section
namespace CW2.Matched

/-- One upward detour can be appended to an actual reversible affine-tail
network. It costs exactly three hidden layers in either direction. -/
theorem append_up_recorded {α η G P t : ℝ} (ha : 0 <α) (hb : α <1)
    (hη : 0 <η) (hG : 0 <G) (hP : 0 <P) (ht : 0≤ t)
    (c : Point) (S : TailState α t c (η,1)) (R : Recorded S)
    (hqold : ∀ X∈Set.Icc 0 t, (S.net.F (X,0)).1≤ c.1) :
    let a := rayAt c (η,1) t (t+P)
    ∃ U : TailState α (t+P+1) (pAdd a (G,0)) (η,-1), ∃ R' : Recorded U,
      R'.steps.map Bend.time=R.steps.map Bend.time++[t+P,t+P+1/2,t+P+1] ∧
      U.net.cost=S.net.cost+3 ∧
      (∀ X∈Set.Icc 0 (t+P), U.net.F (X,0)=S.net.F (X,0)) ∧
      (∀ X∈Set.Icc (t+P) (t+P+1), a.2≤ (U.net.F (X,0)).2 ∧
          (U.net.F (X,0)).1≤ a.1+G) ∧
      (∀ J : Set ℝ, J⊆Set.Ico 0 (t+P) →
        Nonempty (AffinePatch S.net.F J) → Nonempty (AffinePatch U.net.F J)) := by
  dsimp only
  let t1 := t+P
  let a := rayAt c (η,1) t t1
  have ht1 : t≤ t1 := by dsimp [t1]; linarith
  have hta : 0≤ t1 := ht.trans ht1
  have haq : a.1=c.1+η*P := by dsimp [a,t1,rayAt,pAdd,pScale]; ring
  have hq (X : ℝ) (hx : X∈Set.Icc 0 t1) : (S.net.F (X,0)).1≤ a.1 := by
    by_cases hxt : X≤ t
    · have h := hqold X ⟨hx.1,hxt⟩
      rw [haq]; linarith [mul_nonneg hη.le hP.le]
    · rw [S.tail X (le_of_not_ge hxt),haq]
      dsimp [rayAt,pAdd,pScale]
      have h := mul_le_mul_of_nonneg_left (show X-t≤ P by linarith [hx.2]) hη.le
      linarith
  have hcont : Continuous (fun X : ℝ => |(S.net.F (X,0)).2-a.2|) := by
    apply Continuous.abs
    exact (continuous_snd.comp (S.net.contF.comp (continuous_id.prodMk continuous_const))).sub continuous_const
  obtain ⟨H0,hH0⟩ := ((isCompact_Icc : IsCompact (Set.Icc (0:ℝ) t1)).image hcont).bddAbove
  let H := max 0 H0
  have hH : 0≤ H := le_max_left _ _
  have hphase (X : ℝ) (hx : X∈Set.Icc 0 t1) :
      |(S.net.F (X,0)).2-a.2|≤ H :=
    (hH0 (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)
  obtain ⟨M,hMa,hMb⟩ := choose_detour_height ha hb hη hG hH (mul_pos hη hP)
  have hM : 0 <M := hMa.pos
  have hbig : G <η*M := hMa.big
  let v1 : Point := (G,M)
  let v2 : Point := (G,-M)
  let v3 : Point := (η,-1)
  have hv1 : det2 (η,1) v1≠0 := by dsimp [det2,v1]; nlinarith
  have hv2 : det2 v1 v2≠0 := by dsimp [det2,v1,v2]; nlinarith [mul_pos hG hM]
  have hv3 : det2 v2 v3≠0 := by dsimp [det2,v2,v3]; nlinarith
  have hs1 : ∀ X∈Set.Ico 0 t1, S.net.F (X,0)∈pastZone α a (η,1) v1 := by
    intro X hX
    by_cases hh : t≤ X
    · exact S.previous_ray_past t1 hv1 X hh hX.2
    have hx : (pSub (S.net.F (X,0)) a).1≤ -(η*P) := by
      have h := hqold X ⟨hX.1,le_of_not_ge hh⟩
      dsimp [pSub]; rw [haq]; linarith
    have hp : |(pSub (S.net.F (X,0)) a).2|≤ H := hphase X ⟨hX.1,hX.2.le⟩
    exact ⟨detour_past_vertices ha hη hG hMa _ hx hp,
      detour_past_vertices (by positivity : 0 <1/α) hη hG hMb _ hx hp⟩
  let S1 := S.bend ha hb t1 ht1 v1 hv1
  have hp1 : ∀ X∈Set.Icc 0 t1, S1.net.F (X,0)=S.net.F (X,0) :=
    S.bend_past ha hb t1 ht1 v1 hv1 hs1
  let t2 := t1+1/2
  let b := rayAt a v1 t1 t2
  have ht2 : t1≤ t2 := by dsimp [t2]; linarith
  have eb : b=pAdd a (G/2,M/2) := by
    apply Prod.ext <;> dsimp [b,t2,v1,rayAt,pAdd,pScale] <;> ring
  have hs2 : ∀ X∈Set.Ico 0 t2, S1.net.F (X,0)∈pastZone α b v1 v2 := by
    intro X hX
    by_cases hh : t1≤ X
    · exact S1.previous_ray_past t2 hv2 X hh hX.2
    have hx : X∈Set.Icc 0 t1 := ⟨hX.1,le_of_not_ge hh⟩
    rw [hp1 X hx]
    let z := pSub (S.net.F (X,0)) a
    have hz : z.1≤ 0 := sub_nonpos.mpr (hq X hx)
    have hp : |z.2|≤ H := hphase X hx
    have he : pSub (S.net.F (X,0)) b = pSub z (G/2,M/2) := by
      rw [eb]; apply Prod.ext <;> dsimp [z,pAdd,pSub] <;> ring
    change normal α v1 v2 (pSub (S.net.F (X,0)) b) <0 ∧
      normal (1/α) v1 v2 (pSub (S.net.F (X,0)) b) <0
    rw [he]
    exact ⟨detour_past_top ha hη hG hMa z hz hp,
      detour_past_top (by positivity : 0 <1/α) hη hG hMb z hz hp⟩
  let S2 := S1.bend ha hb t2 ht2 v2 hv2
  have hp2 : ∀ X∈Set.Icc 0 t2, S2.net.F (X,0)=S1.net.F (X,0) :=
    S1.bend_past ha hb t2 ht2 v2 hv2 hs2
  let t3 := t2+1/2
  let d := rayAt b v2 t2 t3
  have ht3 : t2≤ t3 := by dsimp [t3]; linarith
  have ed : d=pAdd a (G,0) := by
    unfold d
    rw [eb]
    apply Prod.ext <;> dsimp [t3,v2,rayAt,pAdd,pScale] <;> ring
  have hs3 : ∀ X∈Set.Ico 0 t3, S2.net.F (X,0)∈pastZone α d v2 v3 := by
    intro X hX
    by_cases hh : t2≤ X
    · exact S2.previous_ray_past t3 hv3 X hh hX.2
    have hx2 : X∈Set.Icc 0 t2 := ⟨hX.1,le_of_not_ge hh⟩
    rw [hp2 X hx2]
    by_cases hh' : X≤ t1
    · have hx : X∈Set.Icc 0 t1 := ⟨hX.1,hh'⟩
      rw [hp1 X hx]
      let z := pSub (S.net.F (X,0)) a
      have hz : z.1≤ 0 := sub_nonpos.mpr (hq X hx)
      have hp : |z.2|≤ H := hphase X hx
      have he : pSub (S.net.F (X,0)) d = pSub z (G,0) := by
        rw [ed]; apply Prod.ext <;> dsimp [z,pAdd,pSub] <;> ring
      change normal α v2 v3 (pSub (S.net.F (X,0)) d) <0 ∧
        normal (1/α) v2 v3 (pSub (S.net.F (X,0)) d) <0
      rw [he]
      exact ⟨detour_past_right ha hη hG hMa z hz hp,
        detour_past_right (by positivity : 0 <1/α) hη hG hMb z hz hp⟩
    · have hl : t1≤ X := le_of_not_ge hh'
      rw [S1.tail X hl]
      let u := 2*(X-t1)
      have hu : 0≤ u := by dsimp [u]; linarith
      have hu' : u≤ 1 := by dsimp [u]; dsimp [t2] at hx2; linarith [hx2.2]
      have he : pSub (rayAt a v1 t1 X) d =
          pAdd (pScale (1-u) (pSub (0,0) (G,0))) (pScale u (pSub (G/2,M/2) (G,0))) := by
        rw [ed]; apply Prod.ext <;> dsimp [u,v1,rayAt,pAdd,pScale,pSub] <;> ring
      have hA : normal α v2 v3 (pSub (0,0) (G,0)) <0 :=
        detour_past_right ha hη hG hMa _ (by norm_num) (by simpa using hH)
      have hA' : normal (1/α) v2 v3 (pSub (0,0) (G,0)) <0 :=
        detour_past_right (by positivity : 0 <1/α) hη hG hMb _ (by norm_num) (by simpa using hH)
      have hB : normal α v2 v3 (pSub (G/2,M/2) (G,0)) <0 :=
        detour_apex_right ha hη hG hMa
      have hB' : normal (1/α) v2 v3 (pSub (G/2,M/2) (G,0)) <0 :=
        detour_apex_right (by positivity : 0 <1/α) hη hG hMb
      change normal α v2 v3 (pSub (rayAt a v1 t1 X) d) <0 ∧
        normal (1/α) v2 v3 (pSub (rayAt a v1 t1 X) d) <0
      rw [he]
      exact ⟨normal_blend_neg _ _ _ _ _ hu hu' hA hB,
        normal_blend_neg _ _ _ _ _ hu hu' hA' hB'⟩
  let S3 := S2.bend ha hb t3 ht3 v3 hv3
  have hp3 : ∀ X∈Set.Icc 0 t3, S3.net.F (X,0)=S2.net.F (X,0) :=
    S2.bend_past ha hb t3 ht3 v3 hv3 hs3
  let R1 : Recorded S1 := R.bend ha hb ht t1 (by dsimp [t1]; linarith) v1 hv1 hs1
  let R2 : Recorded S2 := R1.bend ha hb hta t2 (by dsimp [t2]; linarith) v2 hv2 hs2
  let R3 : Recorded S3 := R2.bend ha hb (hta.trans ht2) t3 (by dsimp [t3]; linarith) v3 hv3 hs3
  have htime : t3=t+P+1 := by dsimp [t3,t2,t1]; ring
  change ∃ U : TailState α (t+P+1) (pAdd a (G,0)) (η,-1), _
  rw [←htime,←ed]
  refine ⟨S3,R3,?_,?_,?_,?_,?_⟩
  · simp only [R3,R2,R1,Recorded.bend,List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    rw [htime]
    rfl
  · simp [S3,S2,S1] <;> omega
  · intro X hX
    have hx2 : X∈Set.Icc 0 t2 := ⟨hX.1,hX.2.trans ht2⟩
    have hx3 : X∈Set.Icc 0 t3 := ⟨hX.1,hx2.2.trans ht3⟩
    rw [hp3 X hx3,hp2 X hx2,hp1 X hX]
  · intro X hx
    have hx3 : X∈Set.Icc 0 t3 := ⟨hta.trans hx.1,hx.2⟩
    rw [hp3 X hx3]
    by_cases hh : X≤ t2
    · rw [hp2 X ⟨hx3.1,hh⟩,S1.tail X hx.1]
      change a.2≤ (rayAt a v1 t1 X).2 ∧ (rayAt a v1 t1 X).1≤ a.1+G
      dsimp [rayAt,pAdd,pScale,v1]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) hM.le]
      · nlinarith [mul_le_mul_of_nonneg_right (show X-t1≤ (1:ℝ)/2 by dsimp [t2] at hh; linarith) hG.le]
    · rw [S2.tail X (le_of_not_ge hh)]
      change a.2≤ (rayAt b v2 t2 X).2 ∧ (rayAt b v2 t2 X).1≤ a.1+G
      rw [eb]
      dsimp [rayAt,pAdd,pScale,v2]
      have hlen : X-t2≤ (1:ℝ)/2 := by dsimp [t3] at hx; linarith [hx.2]
      constructor <;>
        nlinarith [mul_le_mul_of_nonneg_right hlen hM.le,mul_le_mul_of_nonneg_right hlen hG.le]
  · intro J hJ hpatch
    obtain ⟨p⟩ := hpatch
    let p1 := S.bend_preserves ha hb t1 ht1 v1 hv1 hs1 p hJ
    have hJ2 : J⊆Set.Ico 0 t2 := fun X hX => ⟨(hJ hX).1,(hJ hX).2.trans_le ht2⟩
    let p2 := S1.bend_preserves ha hb t2 ht2 v2 hv2 hs2 p1 hJ2
    have hJ3 : J⊆Set.Ico 0 t3 := fun X hX => ⟨(hJ2 hX).1,(hJ2 hX).2.trans_le ht3⟩
    exact ⟨S2.bend_preserves ha hb t3 ht3 v3 hv3 hs3 p2 hJ3⟩

end CW2.Matched
