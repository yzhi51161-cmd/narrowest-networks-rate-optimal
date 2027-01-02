import CW2.FastAssemblyDetour
import CW2.MarkerFusionBatch
import CW2.FastScanPlanOuter
import CW2.DetourChart
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
namespace CW2.Batch
open CW2.Fast

def detourMap {α : ℝ} (R : Reversible α) (G : HingeSum) (pl : List Fast.PlannedPass) (base : HingeSum) (γ ε D : ℝ) : Point→Point :=
  (scaleOut D ε).run ∘ (shearY (G.scale ε).run ∘
    (R.I ∘ (scanner pl base α γ ε ∘ (R.F ∘ (scaleIn D ε).run))))

theorem detourMap_output {α D ε : ℝ} (hD : D≠0) (hε : ε≠0)
    (R : Reversible α) (G : HingeSum) (pl : List Fast.PlannedPass) (base : HingeSum) (γ : ℝ) (x y X' Y' : ℝ)
    (hh : R.I (scanner pl base α γ ε (R.F (D*x,ε*y)))=(X',ε*Y')) :
    detourMap R G pl base γ ε D (x,y)=(X'/D,Y'+G.run X') := by
  simp only [detourMap,Function.comp_apply,scaleIn,Affine.run,zero_mul,add_zero,zero_add,hh,
    shearY,HingeSum.run_scale,scaleOut]
  apply Prod.ext <;> dsimp <;> field_simp [hD,hε] <;> ring

theorem detourMap_compiles {α : ℝ} (ha : 0<α) (hb : α<1)
    (R : Reversible α) (G : HingeSum) (pl : List Fast.PlannedPass) (base : HingeSum) (γ ε D : ℝ)
    (hθ : ∀ t∈pl, 0<t.θ)
    (mmax : ℕ) (hmax : ∀ t∈pl, t.spec.blocks≤ mmax)
    (hn : (pl.map Fast.PlannedPass.spec).Pairwise (Fusion.PassNested γ))
    (hsup : ∀ t∈pl.map Fast.PlannedPass.spec, ∀ x∈(correction t γ).knots.map Prod.fst, x∈base.knots.map Prod.fst) :
    Compiles α (2*R.cost+2*G.knots.length+fusedScannerCost (pl.map Fast.PlannedPass.spec) mmax+2*base.knots.length)
      (detourMap R G pl base γ ε D) := by
  have h := compiles_seq
    (compiles_seq (compiles_seq (compiles_seq (compiles_seq
      (compiles_affine α (scaleIn D ε)) R.compF) (compiles_scanner_fused ha hb pl base γ ε mmax hmax hn hsup))
       R.compI) (compiles_shearY ha hb (G.scale ε))) (compiles_affine α (scaleOut D ε))
  simp only [HingeSum.scale_length] at h
  convert h using 1 <;> first | rfl | omega

set_option maxHeartbeats 2000000 in
/-- Assemble the finite valid scanner, concrete piecewise-affine loader,
and coarse spline. The two target equalities are purely scalar spline
identities discharged by the interpolation/table construction. -/
theorem assemble_scanner_detour {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (m : ℕ) (P D : ℝ) (hP : 0 < P) (hD : 0 < D) (hspan : D=startX P m+P)
    (ps : List ScanSpec) (code : ℕ→ℝ)
    (hv : ∀ t∈ps, t.Valid (m+1) P code) (hc : ∀ i < m, code i < code (i+1))
    (G : HingeSum) (T : ℝ→HingeSum) (cap : ℕ) (target : ℝ→ℝ)
    (mmax : ℕ) (hmax : ∀ t∈ps, t.blocks≤ mmax)
    (hnested : ∀ γ, ps.Pairwise (Fusion.PassNested γ))
    (htcap : ∀ γ, (T γ).knots.length≤cap)
    (htsup : ∀ γ, ∀ t∈ps, ∀ x∈(correction t γ).knots.map Prod.fst, x∈(T γ).knots.map Prod.fst)
    (hcore : ∀ i ≤ m, ∀ x : ℝ, startX P i ≤ D*x → D*x ≤ startX P i+P →
       target x=G.run (D*x)+turnSign i*scannerValue ps 0 i (startP P i+turnSign i*(D*x-startX P i)))
    (hgap : ∀ i < m, ∀ x : ℝ, startX P i+P ≤ D*x → D*x ≤ startX P (i+1) →
       target x=G.run (D*x)) :
    ApproximatesShear α (6*m+2*G.knots.length+fusedScannerCost ps mmax+2*cap) target := by
  intro K hK hKdom δ hd
  have hscale : ∀ t∈ps, 0 < t.scale := fun t ht => lt_of_lt_of_le (by norm_num) (hv t ht).2.1
  have hsign : ∀ i ≤ m, ∀ t∈ps, ∀ j < t.blocks, |t.signs i j| ≤  1 := by
    intro i hi t ht j hj
    rcases (hv t ht).2.2.2.2.2.2.2 i (by omega) j hj with h|h
    · simp [h]
    · simp [h]
  let lip := scannerLip ps
  let Amax := 3*scannerAmplitude ps
  have hlip : 0 ≤ lip := scannerLip_nonneg ps hscale
  have hA : 0 ≤ Amax := by dsimp [Amax]; linarith [scannerAmplitude_nonneg ps]
  let γ := min ((1:ℝ)/8) (δ/(16*(lip+1)))
  have hg : 0 < γ := by dsimp [γ]; positivity
  have hg1 : γ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hgδ : lip*γ ≤ δ/16 := by
    have he := mul_le_mul_of_nonneg_left (min_le_right ((1:ℝ)/8) (δ/(16*(lip+1)))) hlip
    have he' : lip*(δ/(16*(lip+1))) ≤ δ/16 := by
      rw [show lip*(δ/(16*(lip+1)))=δ/16*(lip/(lip+1)) by field_simp [show lip+1≠0 by positivity] <;> ring]
      have hp : lip/(lip+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ δ/16)
    exact he.trans he'
  let tol := δ/(16*((ps.length:ℝ)+1))
  have htol : 0 < tol := by dsimp [tol]; positivity
  have hsumtol : (ps.length:ℝ)*tol ≤ δ/16 := by
    dsimp [tol]; field_simp; nlinarith
  obtain ⟨pl,hpl,rad,hrad,hθ,hend,hrow⟩ := prepare_scan_outer ha hb ps (m+1) P γ tol code hg hg1 htol hv
  obtain ⟨η,hη,hηsmall,hηcode⟩ := choose_row_slope hP (show 0 < rad/8 by positivity) code m hc
  obtain ⟨S⟩ := rowLoader_exists ha hb hη hP code m hηcode
  obtain ⟨rChart,M,hChart,hM,hun⟩ := detour_unload_ready S hP (show 0<γ/4 by positivity)
  let lc := slopeBudget G
  have hlc : 0 ≤ lc := slopeBudget_nonneg G
  obtain ⟨Y,hY⟩ := (hK.image (continuous_abs.comp continuous_snd)).bddAbove
  let Ymax := max 0 Y
  have hYmax : 0 ≤ Ymax := le_max_left _ _
  have hyb : ∀ z∈K, |z.2| ≤  Ymax := fun z hz =>
    (hY (Set.mem_image_of_mem (fun z : Point => |z.2|) hz)).trans (le_max_right _ _)
  let Q : Set Point := Set.Icc 0 D ×ˢ Set.Icc (-1) 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  let μ := min (rad/8) (γ/8)
  have hμ : 0<μ := by dsimp [μ]; positivity
  obtain ⟨rLoad,hrLoad,hLoad⟩ := (Metric.uniformContinuousOn_iff.mp
    (hQ.uniformContinuousOn_of_continuous S.tail.net.contF.continuousOn)) μ hμ
  let limits : List (ℝ×ℝ) :=
    [(Ymax+1,1),(Ymax,rLoad),(Amax,rad/8),
      (Ymax+(M+1)*Amax,rChart),(M*Amax*(1/D+lc),δ/8)]
  have hlimits : ∀ a∈limits, 0<a.2 := by
    intro a aa
    simp [limits] at aa
    rcases aa with e|e|e|e|e <;> subst a <;> positivity
  obtain ⟨ε,hε,_,he⟩ := choose_small_scale limits hlimits
  have heUnit : ε*(Ymax+1)<1 := by
    simpa [abs_of_nonneg (show 0≤Ymax+1 by linarith)] using he (Ymax+1,1) (by simp [limits])
  have heLoad : ε*Ymax<rLoad := by
    simpa [abs_of_nonneg hYmax] using he (Ymax,rLoad) (by simp [limits])
  have heTube : ε*Amax<rad/8 := by
    simpa [abs_of_nonneg hA] using he (Amax,rad/8) (by simp [limits])
  have heChart : ε*(Ymax+(M+1)*Amax)<rChart := by
    simpa [abs_of_nonneg (by positivity : 0≤Ymax+(M+1)*Amax)] using
      he (Ymax+(M+1)*Amax,rChart) (by simp [limits])
  have heOut : ε*(M*Amax*(1/D+lc))≤δ/8 := by
    have hh := he (M*Amax*(1/D+lc),δ/8) (by simp [limits])
    rw [abs_of_nonneg (by positivity : 0≤M*Amax*(1/D+lc))] at hh
    exact hh.le
  let base := T γ
  have hsup : ∀ t∈pl.map Fast.PlannedPass.spec, ∀ x∈(correction t γ).knots.map Prod.fst, x∈base.knots.map Prod.fst := by rw [hpl]; exact htsup γ
  let F := detourMap S.tail.net G pl base γ ε D
  have hmmax : ∀ t∈pl, t.spec.blocks≤ mmax := by
    intro t ht
    apply hmax
    rw [←hpl]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have hnest : (pl.map Fast.PlannedPass.spec).Pairwise (Fusion.PassNested γ) := by rw [hpl]; exact hnested γ
  have hcmp := detourMap_compiles ha hb S.tail.net G pl base γ ε D hθ mmax hmmax hnest hsup
  have hcmp' : Compiles α (6*m+2*G.knots.length+fusedScannerCost ps mmax+2*cap) F := by
    dsimp [F]; rw [S.cost,hpl] at hcmp
    apply compiles_mono hcmp
    have := htcap γ
    dsimp [base]
    omega
  obtain ⟨N,hN,hEq⟩ := hcmp' K hK
  refine ⟨N,hN,?_⟩
  intro z hz
  let x := z.1
  let y := z.2
  let X := D*x
  let loaded := S.tail.net.F (X,ε*y)
  let q := loaded.1
  let p := loaded.2
  have hy : |y| ≤  Ymax := hyb z hz
  have hxdom := hKdom z hz
  have hx0 : 0 ≤ X := mul_nonneg hD.le hxdom.1
  have hx1 : X ≤ startX P m+P := by rw [←hspan]; exact mul_le_of_le_one_right hD.le hxdom.2
  have hYabs : |ε*y|≤ε*Ymax := by
    rw [abs_mul,abs_of_pos hε]; exact mul_le_mul_of_nonneg_left hy hε.le
  have hYone : |ε*y|≤1 := by nlinarith
  have hxD : X≤D := by rw [hspan]; exact hx1
  have hz1 : (X,ε*y)∈Q := ⟨⟨hx0,hxD⟩,abs_le.mp hYone⟩
  have hz0 : (X,(0:ℝ))∈Q := ⟨⟨hx0,hxD⟩,by norm_num⟩
  have hdist : dist loaded (S.tail.net.F (X,0))<μ := by
    apply hLoad _ hz1 _ hz0
    simp only [Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,sub_zero]
    rw [max_eq_right (abs_nonneg (ε*y))]
    exact hYabs.trans_lt heLoad
  simp only [Prod.dist_eq,Real.dist_eq] at hdist
  have hqcenter : |q-(S.tail.net.F (X,0)).1|≤rad/8 :=
    ((le_max_left _ _).trans hdist.le).trans (min_le_left _ _)
  have hphase : |p-(S.tail.net.F (X,0)).2|≤γ/8 :=
    ((le_max_right _ _).trans hdist.le).trans (min_le_right _ _)
  have hF : N.eval α z=F (x,y) := by simpa [x,y] using hEq hz
  rw [hF]
  rcases locate_row hP m hx0 hx1 with ⟨i,hi,hX,hX'⟩|⟨i,hi,hX,hX'⟩
  · let p0 := startP P i+turnSign i*(X-startX P i)
    have hcenter := S.core hi X ⟨hX,hX'⟩
    have hp0 : 0 ≤ p0 ∧ p0 ≤ P := by
      rcases turnSign_cases i with h|h <;> simp [p0,startP,h] <;> constructor <;> linarith
    have hpclose : |p-p0| ≤ γ/8 := by simpa [rowCenter,p0,hcenter] using hphase
    have hp' : -γ/2 ≤ p ∧ p ≤ P+γ/2 := by
      obtain ⟨b,c⟩ := abs_le.mp hpclose
      constructor <;> linarith [hp0.1,hp0.2]
    have hq0 : |q-(code i+η*(X-startX P i))|≤rad/8 := by
      simpa [hcenter,rowCenter] using hqcenter
    have hqclose : |q-code i|+ε*Amax≤rad/2 := by
      have hh := abs_add_le (q-(code i+η*(X-startX P i))) (η*(X-startX P i))
      rw [show q-(code i+η*(X-startX P i))+η*(X-startX P i)=q-code i by ring,
        abs_of_nonneg (mul_nonneg hη.le (sub_nonneg.mpr hX))] at hh
      have hm := mul_le_mul_of_nonneg_left (show X-startX P i≤P by linarith) hη.le
      linarith only [hq0,hh,hm,heTube,hηsmall,hrad]
    obtain ⟨A,hscan,hAbound,hAerror⟩ := scanner_row α pl base (code i) p q rad γ ε tol i hε.le
      (fun t ht => lt_of_lt_of_le hg1 ((hv t.spec (by rw [←hpl]; exact List.mem_map.mpr ⟨t,ht,rfl⟩)).2.1))
      (by rw [hpl]; dsimp [Amax] at hqclose; nlinarith [mul_nonneg hε.le (scannerAmplitude_nonneg ps)]) (by
        intro t ht v hv'
        have hB := B_le_scannerAmplitude ps t.spec (by rw [←hpl]; exact List.mem_map.mpr ⟨t,ht,rfl⟩)
        have hB2 : t.spec.B≤Amax := hB.trans (by dsimp [Amax]; linarith [scannerAmplitude_nonneg ps])
        have hm := mul_le_mul_of_nonneg_left hB2 hε.le
        exact hrow t ht i (by omega) v p ε hv' hp'.1 hp'.2 hε.le (by linarith only [heTube,hm,hrad]))
    rw [hpl] at hAbound hAerror
    have hlen : pl.length=ps.length := by rw [←hpl,List.length_map]
    rw [hlen] at hAerror
    have hE := scanner_value_shrink ps γ i p hg
      (fun t ht => lt_of_lt_of_le hg1 (hv t ht).2.1) (hsign i hi)
    have hL := scanner_value_lip ps i p p0 hscale (hsign i hi)
    have hAideal : |A-scannerValue ps 0 i p0| ≤ δ/4 := by
      have h1 := abs_sub_le A (scannerValue ps γ i p) (scannerValue ps 0 i p0)
      have h2 := abs_sub_le (scannerValue ps γ i p) (scannerValue ps 0 i p) (scannerValue ps 0 i p0)
      have hm := mul_le_mul_of_nonneg_left hpclose hlip
      change |scannerValue ps γ i p-scannerValue ps 0 i p| ≤  lip*γ at hE
      change |scannerValue ps 0 i p-scannerValue ps 0 i p0| ≤  lip*|p-p0| at hL
      linarith only [h1,h2,hAerror,hE,hL,hm,hgδ,hsumtol,hd]
    obtain ⟨X',hXerr,hunload⟩ : ∃ X' : ℝ, |X'-X|≤M*(ε*Amax) ∧
        S.tail.net.I (scanner pl base α γ ε loaded)=(X',ε*(y+turnSign i*A)) := by
      change ∃ X' : ℝ, |X'-X|≤M*(ε*Amax) ∧
        S.tail.net.I (scanner pl base α γ ε (q,p))=(X',ε*(y+turnSign i*A))
      rw [hscan]
      by_cases hA0 : A=0
      · subst A
        refine ⟨X,by simp; positivity,?_⟩
        simp only [mul_zero,add_zero]
        exact S.tail.net.left _
      have hpguard : ¬ (p≤γ/2 ∨ P-γ/2≤p) := by
        intro hpg
        have hh := scanner_at_end α pl base γ ε q p (fun t ht x => hend t ht x p ε hpg)
        rw [hscan] at hh
        have he0 := congrArg Prod.fst hh
        dsimp at he0
        exact hA0 ((mul_eq_zero.mp (show ε*A=0 by linarith [he0])).resolve_left hε.ne')
      have hp0margin : γ/4≤p0 ∧ p0≤P-γ/4 := by
        have hh := abs_le.mp hpclose
        constructor
        · by_contra! bad; exact hpguard (Or.inl (by linarith [hh.2]))
        · by_contra! bad; exact hpguard (Or.inr (by linarith [hh.1]))
      obtain ⟨hxx,hxx'⟩ := core_margin i hp0margin.1 hp0margin.2
      have hsmall : |ε*y|+(M+1)*|ε*A|<rChart := by
        rw [abs_mul,abs_mul,abs_of_pos hε]
        have h1 := mul_le_mul_of_nonneg_left hy hε.le
        have h2 := mul_le_mul_of_nonneg_left hAbound (show 0≤(M+1)*ε by positivity)
        nlinarith only [h1,h2,heChart]
      obtain ⟨X',he,hU⟩ := hun i hi X ⟨hxx,hxx'⟩ (ε*y) (ε*A) hsmall
      refine ⟨X',?_,?_⟩
      · rw [abs_mul,abs_of_pos hε] at he
        exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAbound hε.le) hM)
      · change S.tail.net.I (q+ε*A,p)=_
        rw [show ε*(y+turnSign i*A)=ε*y+turnSign i*(ε*A) by ring]
        exact hU
    have hout : F (x,y)=(X'/D,y+turnSign i*A+G.run X') := by
      apply detourMap_output hD.ne' hε.ne'
      exact hunload
    rw [hout]
    have htarg := hcore i hi x hX hX'
    change target x=G.run X+turnSign i*scannerValue ps 0 i p0 at htarg
    have hgerr : |G.run X'-G.run X| ≤  lc*|X'-X| := G.lipschitz_est X' X
    have hsum : |X'/D-x|+|y+turnSign i*A+G.run X'-(y+target x)| < δ := by
      have hXdiv : |X'/D-x|=|X'-X|/D := by
        rw [show X'/D-x=(X'-X)/D by dsimp [X];field_simp <;> ring,abs_div,abs_of_pos hD]
      have hYdiff :
          |y+turnSign i*A+G.run X'-(y+target x)| ≤
          |A-scannerValue ps 0 i p0|+|G.run X'-G.run X| := by
        rw [htarg,show y+turnSign i*A+G.run X'-(y+(G.run X+turnSign i*scannerValue ps 0 i p0))=
          turnSign i*(A-scannerValue ps 0 i p0)+(G.run X'-G.run X) by ring]
        have hh := abs_add_le (turnSign i*(A-scannerValue ps 0 i p0)) (G.run X'-G.run X)
        rw [abs_mul,show |turnSign i|=1 by rcases turnSign_cases i with h|h <;> simp [h],one_mul] at hh
        exact hh
      have hbound := mul_le_mul_of_nonneg_right hXerr (show 0 ≤ 1/D+lc by positivity)
      rw [hXdiv]
      have hh : |X'-X|/D+lc*|X'-X| = |X'-X| * (1/D+lc) := by ring
      nlinarith only [hbound,heOut,hgerr,hYdiff,hAideal,hh,hd]
    exact (planeError_le_sum _ _).trans_lt (by simpa [shearY,x,y] using hsum)
  · have hcenter := S.oldGap i hi X ⟨hX,hX'⟩
    have hg0 : p≤γ/2 ∨ P-γ/2≤p := by
      obtain ⟨h1,h2⟩ := abs_le.mp hphase
      rcases hcenter with hh|hh
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hs := scanner_at_end α pl base γ ε q p (fun t ht x => hend t ht x p ε hg0)
    have hunload : S.tail.net.I (scanner pl base α γ ε loaded)=(X,ε*y) := by
      change S.tail.net.I (scanner pl base α γ ε (q,p))=_
      rw [hs]
      exact S.tail.net.left _
    have hout : F (x,y)=(X/D,y+G.run X) := by
      apply detourMap_output hD.ne' hε.ne'
      exact hunload
    change planeError (F (x,y)) (x,y+target x)<δ
    rw [hout,hgap i hi x hX hX',show X/D=x by dsimp [X]; field_simp]
    simpa [planeError,X] using hd


end CW2.Batch
