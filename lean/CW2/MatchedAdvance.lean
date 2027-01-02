import CW2.MatchedPrefix

noncomputable section
namespace CW2.Matched
open CW2.Stability

set_option maxHeartbeats 2000000 in
/-- One new corner: preserve the preceding path, then match exactly the
next straight piece. Relative preactivation control is proved at the same
time, including the common zero. -/
theorem Prefix.advance {α : ℝ} (ha : 0<α) (hb : α<1) {N : ℕ} {g : Grid N}
    (R : Reference α g) (G : ℝ→ℝ) (s b : ℕ→ℝ)
    (hG : ∀ i ≤ N, ∀ X∈Set.Icc (g.v i) (g.v (i+1)), G X=s i*X+b i)
    {k : ℕ} (hk : k<N) (P : Prefix R G s b k) : Nonempty (Prefix R G s b (k+1)) := by
  have hk' : k<R.bs.length := by rw [R.length]; exact hk
  let B := R.bs[k]
  obtain ⟨ht,hd,hpast,hray⟩ := R.cuts k hk'
  change B.time=g.v (k+1) at ht
  change det2 B.vin B.vout≠0 at hd
  change ∀ X∈Set.Ico 0 B.time, R.path k X∈pastZone α B.center B.vin B.vout at hpast
  change ∀ X≥B.time, R.path k X=rayAt B.center B.vin B.time X at hray
  let T := g.v (k+1)
  let U := g.v (k+2)
  have hTU : T<U := g.step (k+1) (by omega)
  have hTm : T∈g.domain := g.vertex_mem (by omega)
  have hUm : U∈g.domain := g.vertex_mem (by omega)
  have hTk : g.v k≤T := (g.step k (by omega)).le
  have hT : B.time=T := ht
  have h0 : |(0:ℝ)|<P.radius := by simpa using P.rad_pos
  have href0 (X : ℝ) : familyPath R G s b P.fs 0 X=R.path k X :=
    familyPath_zero R G s b P.fs k P.fs_zero X
  have hrefCell : OnCells g (R.path k) := by
    have h := P.cells 0 h0
    rw [show familyPath R G s b P.fs 0=R.path k by funext X; exact href0 X] at h
    exact h
  have hcenter (ε : ℝ) (hε : |ε|<P.radius) :
      familyPath R G s b P.fs ε T=B.center := by
    rw [P.matched ε hε T hTm le_rfl,hray T hT.le,hT,rayAt_start]
  let v : ℝ→Point := fun ε => (P.future ε).linear (1,ε*s (k+1))
  have hvcont : ContinuousAt v 0 := by
    apply P.future_cont.tangent
    fun_prop
  have hv0 : v 0=B.vin := by
    have hc := P.tail 0 h0 T hTm hTk
    rw [hcenter 0 h0,graph_zero] at hc
    have hh := P.tail 0 h0 U hUm (hTk.trans hTU.le)
    rw [href0,hray U (hT.le.trans hTU.le),hT,graph_zero] at hh
    have hv := tangent_eq_of_ray (P.future 0) B.center B.vin T U hTU hc.symm hh.symm
    simpa [v] using hv
  let F : ℝ→Bend := fun ε => ⟨B.time,B.center,v ε,B.vout⟩
  have hF0 : F 0=B := by
    change (⟨B.time,B.center,v 0,B.vout⟩ : Bend)=B
    rw [hv0]
  have hdet0 : det2 (v 0) B.vout≠0 := by rw [hv0]; exact hd
  have hwcont : ContinuousAt (fun _ : ℝ => B.vout) 0 := continuousAt_const
  obtain ⟨rD,hrD,hD⟩ := det_nonzero_radius hvcont hwcont hdet0
  let a (β X : ℝ) := normal β B.vin B.vout (pSub (R.path k X) B.center)
  let q (β ε X : ℝ) := normal β (v ε) B.vout (pSub (familyPath R G s b P.fs ε X) B.center)
  have hqa (β X : ℝ) : q β 0 X=a β X := by dsimp [q,a]; rw [hv0,href0]
  have haT (β : ℝ) : a β T=0 := by
    dsimp [a]; rw [hray T hT.le,hT,rayAt_start]
    simp [normal,det2,pSub,pScale]
  have hqT (β ε : ℝ) (hε : |ε|<P.radius) : q β ε T=0 := by
    dsimp [q]; rw [hcenter ε hε]
    simp [normal,det2,pSub,pScale]
  have hneg (β : ℝ) (hβ : β=α ∨ β=1/α) (X : ℝ) (hX : X∈g.domain) (hXT : X<T) :
      a β X<0 := by
    have h := hpast X ⟨hX.1,by rwa [hT]⟩
    rcases hβ with rfl|rfl
    · exact h.1
    · exact h.2
  have hpos (β X : ℝ) (_ : X∈g.domain) (hTX : T<X) : 0<a β X := by
    dsimp [a]
    rw [hray X (hT.le.trans hTX.le),hT,rayAt_sub,normal_scale,normal_v _ hd,mul_one]
    exact sub_pos.mpr hTX
  have hnweak (β : ℝ) (hβ : β=α ∨ β=1/α) (X : ℝ) (hX : X∈g.domain) (hh : X≤T) :
      a β X≤0 := by
    rcases hh.lt_or_eq with h|h
    · exact (hneg β hβ X hX h).le
    · rw [h,haT]
  have hpweak (β X : ℝ) (hX : X∈g.domain) (hh : T≤X) : 0≤a β X := by
    rcases hh.lt_or_eq with h|h
    · exact (hpos β X hX h).le
    · rw [←h,haT]
  have hrel (β : ℝ) (hβ : β=α ∨ β=1/α) (d : ℝ) (hd' : 0<d) :
      ∃ r : ℝ, 0<r ∧ r≤P.radius ∧ ∀ ε, |ε|<r → ∀ X∈g.domain,
        |q β ε X-a β X|≤d*|a β X| := by
    apply relative_grid g (k+1) (by omega) (a β) (q β) P.radius P.rad_pos
    · exact hrefCell.normal β B.center B.vin B.vout
    · intro ε hε; exact (P.cells ε hε).normal β B.center (v ε) B.vout
    · intro X
      apply normal_contAt β hvcont continuousAt_const
      · have hc := P.path_cont X
        unfold pSub; fun_prop
      · exact hdet0
    · exact hqa β
    · exact ⟨haT β,fun ε hε => hqT β ε hε⟩
    · exact hneg β hβ
    · exact hpos β
    · exact hd'
  obtain ⟨r1,hr1,hr1P,h1⟩ := hrel α (Or.inl rfl) (1/2) (by norm_num)
  obtain ⟨r2,hr2,hr2P,h2⟩ := hrel (1/α) (Or.inr rfl) (1/2) (by norm_num)
  let r := min rD (min r1 r2)
  have hr : 0<r := lt_min hrD (lt_min hr1 hr2)
  have hr1' : r≤r1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr2' : r≤r2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrP : r≤P.radius := hr1'.trans hr1P
  have hDalt (ε : ℝ) (hε : |ε|<r) : det2 (v ε) B.vout≠0 :=
    hD ε (hε.trans_le (min_le_left _ _))
  have haltn (ε : ℝ) (hε : |ε|<r) (X : ℝ) (hX : X∈g.domain) (hXT : X≤T) :
      q α ε X≤0 ∧ q (1/α) ε X≤0 :=
    ⟨relative_sign_nonpos le_rfl (hnweak α (Or.inl rfl) X hX hXT) (h1 ε (hε.trans_le hr1') X hX),
     relative_sign_nonpos le_rfl (hnweak (1/α) (Or.inr rfl) X hX hXT) (h2 ε (hε.trans_le hr2') X hX)⟩
  have haltp (ε : ℝ) (hε : |ε|<r) (X : ℝ) (hX : X∈g.domain) (hTX : T≤X) :
      0≤q α ε X ∧ 0≤q (1/α) ε X :=
    ⟨relative_sign_nonneg le_rfl (hpweak α X hX hTX) (h1 ε (hε.trans_le hr1') X hX),
     relative_sign_nonneg le_rfl (hpweak (1/α) X hX hTX) (h2 ε (hε.trans_le hr2') X hX)⟩
  have hRefNext (X : ℝ) : R.path (k+1) X=B.run α (R.path k X) := by
    unfold Reference.path
    rw [List.take_succ_eq_append_getElem hk',planEval_snoc]
    rfl
  let A' : ℝ→Affine := fun ε => (futureAffine α B.center (v ε) B.vout).after (P.future ε)
  have hAc : ContAffine A' :=
    (future_contAt α continuousAt_const hvcont continuousAt_const hdet0).after P.future_cont
  refine ⟨{ fs := P.fs++[F]
            fs_zero := ?_
            vin_cont := ?_
            fixed := ?_
            future := A'
            future_cont := hAc
            radius := r
            rad_pos := hr
            dets := ?_
            path_cont := ?_
            cells := ?_
            matched := ?_
            tail := ?_
            aligned := ?_ }⟩
  · rw [List.map_append,P.fs_zero,List.map_singleton,hF0,List.take_succ_eq_append_getElem hk']
  · intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact P.vin_cont f hf
    · simp only [List.mem_singleton] at hf; subst f
      exact hvcont
  · intro f hf ε
    rcases List.mem_append.mp hf with hf|hf
    · exact P.fixed f hf ε
    · simp only [List.mem_singleton] at hf; subst f
      exact ⟨rfl,rfl,rfl⟩
  · intro ε hε f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact P.dets ε (hε.trans_le hrP) f hf
    · simp only [List.mem_singleton] at hf; subst f; exact hDalt ε hε
  · intro X
    simp only [familyPath_snoc,Bend.run,F]
    exact corner_family_contAt α continuousAt_const hvcont continuousAt_const (P.path_cont X) hdet0
  · intro ε hε
    have hc := (P.cells ε (hε.trans_le hrP)).corner ha hb B.center (hDalt ε hε)
      (k+1) (by omega) (haltn ε hε) (haltp ε hε)
    have he : familyPath R G s b (P.fs++[F]) ε=
        (fun X => corner α B.center (v ε) B.vout (familyPath R G s b P.fs ε X)) := by
      funext X; rw [familyPath_snoc]; rfl
    rw [he]
    exact hc
  · intro ε hε X hX hXU
    rw [familyPath_snoc,hRefNext]
    change corner α B.center (v ε) B.vout (familyPath R G s b P.fs ε X)=
      corner α B.center B.vin B.vout (R.path k X)
    by_cases hh : X≤T
    · have hn := haltn ε hε X hX hh
      rw [corner_past ha hb B.center (hDalt ε hε) _ hn.1 hn.2,
        corner_past ha hb B.center hd _ (hnweak α (Or.inl rfl) X hX hh)
          (hnweak (1/α) (Or.inr rfl) X hX hh)]
      exact P.matched ε (hε.trans_le hrP) X hX hh
    · have hTX := (le_of_not_ge hh)
      have hG1 := hG (k+1) (by omega) T ⟨le_rfl,hTU.le⟩
      have hG2 := hG (k+1) (by omega) X ⟨hTX,hXU⟩
      have hz := P.tail ε (hε.trans_le hrP) T hTm hTk
      rw [hcenter ε (hε.trans_le hrP)] at hz
      rw [P.tail ε (hε.trans_le hrP) X hX (hTk.trans hTX),
        affine_graph_ray _ G ε _ _ T X B.center hG1 hG2 hz.symm,
        hray X (hT.le.trans hTX),hT]
      change corner α B.center (v ε) B.vout (pAdd B.center (pScale (X-T) (v ε)))=
        corner α B.center B.vin B.vout (pAdd B.center (pScale (X-T) B.vin))
      rw [corner_ray ha hb B.center (hDalt ε hε) (sub_nonneg.mpr hTX),
        corner_ray ha hb B.center hd (sub_nonneg.mpr hTX)]
  · intro ε hε X hX hTX
    have hp := haltp ε hε X hX hTX
    rw [familyPath_snoc]
    change corner α B.center (v ε) B.vout (familyPath R G s b P.fs ε X)=
      ((futureAffine α B.center (v ε) B.vout).after (P.future ε)).run (graph G ε X)
    rw [corner_future hb B.center _ _ _ hp.1 hp.2,←futureAffine_eval,Affine.run_after,
      P.tail ε (hε.trans_le hrP) X hX (hTk.trans hTX)]
  · intro d hd'
    obtain ⟨r0,hr0,hr0P,h0align⟩ := P.aligned d hd'
    obtain ⟨r3,hr3,hr3P,h3⟩ := hrel α (Or.inl rfl) d hd'
    obtain ⟨r4,hr4,hr4P,h4⟩ := hrel (1/α) (Or.inr rfl) d hd'
    let r' := min r (min r0 (min r3 r4))
    refine ⟨r',lt_min hr (lt_min hr0 (lt_min hr3 hr4)),min_le_left _ _,?_⟩
    intro ε hε X hX
    have hε0 : |ε|<r0 := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε3 : |ε|<r3 := hε.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hε4 : |ε|<r4 := hε.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [List.map_append,matchedBases_append]
    constructor
    · exact h0align ε hε0 X hX
    · have he0 : refChain α (P.fs.map (layerPair α ε)) (R.A.run (X,0))=R.path k X := by
        rw [refChain_layerPair,P.fs_zero]; rfl
      have he1 : altChain α (P.fs.map (layerPair α ε)) ((initialAlt R.A (s 0) (b 0) ε).run (graph G ε X))=
          familyPath R G s b P.fs ε X := by
        rw [altChain_layerPair]; rfl
      rw [he0,he1]
      simp only [List.map_singleton,matchedBases,and_true]
      apply layerPair_baseAligned
      · rw [encode_eval,encode_eval,hF0]
        exact h3 ε hε3 X hX
      · rw [encode_eval,encode_eval,hF0]
        exact h4 ε hε4 X hX

end CW2.Matched
