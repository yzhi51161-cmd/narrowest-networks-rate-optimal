import CW2.ScanError
import CW2.CoreCoordinates
import CW2.PlaneToScalar
import CW2.SmallScale

noncomputable section
namespace CW2

theorem slopeBudget_nonneg (h : HingeSum) : 0 ≤ slopeBudget h := by
  unfold slopeBudget
  apply add_nonneg (abs_nonneg _)
  apply List.sum_nonneg
  intro u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  exact abs_nonneg _

theorem scannerAmplitude_nonneg (ps : List ScanSpec) : 0 ≤ scannerAmplitude ps := by
  unfold scannerAmplitude
  apply List.sum_nonneg
  intro u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  unfold ScanSpec.B; positivity

theorem B_le_scannerAmplitude (ps : List ScanSpec) (p : ScanSpec) (hp : p∈ps) :
    p.B ≤ scannerAmplitude ps := by
  have hB : 0 ≤ p.B := by unfold ScanSpec.B; positivity
  induction ps with
  | nil => simp at hp
  | cons t ps ih =>
    have ht : 0 ≤ 2*t.B := by unfold ScanSpec.B; positivity
    change p.B≤2*t.B+scannerAmplitude ps
    rcases List.mem_cons.mp hp with h | h
    · subst p; linarith [scannerAmplitude_nonneg ps]
    · linarith [ih h]

/-- One positive parameter meets any finite list of strict linear constraints. -/
theorem small_parameter (l : List (ℝ×ℝ))
    (h : ∀ a∈l, 0 < a.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a∈l, ε*|a.1| ≤  a.2 := by
  obtain ⟨ε,hε,_,hall⟩ := choose_small_scale l h
  exact ⟨ε,hε,fun a ha => (hall a ha).le⟩

def scaleIn (D ε : ℝ) : Affine := ⟨D,0,0,ε,0,0⟩
def scaleOut (D ε : ℝ) : Affine := ⟨1/D,0,0,1/ε,0,0⟩
def compiledScannerMap (g h G : HingeSum) (pl : List PlannedPass) (γ ε D : ℝ) : Point→Point :=
  (scaleOut D ε).run ∘ (shearY (G.scale ε).run ∘
    (unloader g.run h.run ∘ (scanner pl γ ε ∘ (loader g.run h.run ∘ (scaleIn D ε).run))))

theorem compiledScanner_compiles {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (g h G : HingeSum) (pl : List PlannedPass) (γ ε D : ℝ)
    (hθ : ∀ t∈pl, 0 < t.θ) :
    Compiles α (4*g.knots.length+4*h.knots.length+2*G.knots.length+
      scannerCost (pl.map PlannedPass.spec)) (compiledScannerMap g h G pl γ ε D) := by
  have hi := compiles_affine α (scaleIn D ε)
  have ho := compiles_affine α (scaleOut D ε)
  have hg := compiles_loader ha hb g h
  have hh := compiles_unloader ha hb g h
  have hs := compiles_scanner ha hb pl hθ γ ε
  have hG := compiles_shearY ha hb (G.scale ε)
  have hc := compiles_seq (compiles_seq (compiles_seq (compiles_seq (compiles_seq hi hg) hs) hh) hG) ho
  simp only [HingeSum.scale_length] at hc
  convert hc using 1 <;> omega

theorem scannerMap_output {D ε : ℝ} (hD : D≠0) (hε : ε≠0)
    (g h G : HingeSum) (pl : List PlannedPass) (γ : ℝ) (x y X' Y' : ℝ)
    (hh : unloader g.run h.run (scanner pl γ ε (loader g.run h.run (D*x,ε*y)))=(X',ε*Y')) :
    compiledScannerMap g h G pl γ ε D (x,y)=(X'/D,Y'+G.run X') := by
  simp only [compiledScannerMap,Function.comp_apply,scaleIn,Affine.run,zero_mul,add_zero,zero_add,hh,
    shearY,HingeSum.run_scale,scaleOut]
  apply Prod.ext <;> dsimp <;> field_simp [hD,hε] <;> ring

set_option maxHeartbeats 2000000 in
/-- Assemble the finite valid scanner, concrete piecewise-affine loader,
and coarse spline. The two target equalities are purely scalar spline
identities discharged by the interpolation/table construction. -/
theorem assemble_scanner {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (m : ℕ) (P D : ℝ) (hP : 0 < P) (hD : 0 < D) (hspan : D=startX P m+P)
    (ps : List ScanSpec) (code : ℕ→ℝ)
    (hv : ∀ t∈ps, t.Valid (m+1) P code) (hc : ∀ i < m, code i < code (i+1))
    (G : HingeSum) (target : ℝ→ℝ)
    (hcore : ∀ i ≤ m, ∀ x : ℝ, startX P i ≤ D*x → D*x ≤ startX P i+P →
       target x=G.run (D*x)+turnSign i*scannerValue ps 0 i (startP P i+turnSign i*(D*x-startX P i)))
    (hgap : ∀ i < m, ∀ x : ℝ, startX P i+P ≤ D*x → D*x ≤ startX P (i+1) →
       target x=G.run (D*x)) :
    ApproximatesShear α (16*(m+1)+2*G.knots.length+scannerCost ps) target := by
  intro K hK hKdom δ hd
  have hscale : ∀ t∈ps, 0 < t.scale := fun t ht => lt_of_lt_of_le (by norm_num) (hv t ht).2.1
  have hsign : ∀ i ≤ m, ∀ t∈ps, ∀ j < t.blocks, |t.signs i j| ≤  1 := by
    intro i hi t ht j hj
    rcases (hv t ht).2.2.2.2.2.2.2 i (by omega) j hj with h|h
    · simp [h]
    · simp [h]
  let lip := scannerLip ps
  let Amax := scannerAmplitude ps
  have hlip : 0 ≤ lip := scannerLip_nonneg ps hscale
  have hA : 0 ≤ Amax := scannerAmplitude_nonneg ps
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
  obtain ⟨pl,hpl,rad,hrad,hθ,hend,hrow⟩ := prepare_scan ps (m+1) P γ tol code hg hg1 htol hv
  obtain ⟨η,hη,hηsmall,hηcode⟩ := choose_row_slope hP (show 0 < rad/8 by positivity) code m hc
  let g := layoutG η P code m
  let h := layoutH η P code m
  have hgcost : g.knots.length=2*(m+1) := by simp [g,layoutG]; omega
  have hhcost : h.knots.length=2*(m+1) := by simp [h,layoutH]; omega
  let lh := slopeBudget h
  let lc := slopeBudget G
  have hlh : 0 ≤ lh := slopeBudget_nonneg h
  have hlc : 0 ≤ lc := slopeBudget_nonneg G
  obtain ⟨Y,hY⟩ := (hK.image (continuous_abs.comp continuous_snd)).bddAbove
  let Ymax := max 0 Y
  have hYmax : 0 ≤ Ymax := le_max_left _ _
  have hyb : ∀ z∈K, |z.2| ≤  Ymax := fun z hz =>
    (hY (Set.mem_image_of_mem (fun z : Point => |z.2|) hz)).trans (le_max_right _ _)
  -- Four simultaneous positive upper bounds are enough; no compact set or
  -- accuracy enters the depth count.
  let limits : List (ℝ×ℝ) :=
    [(Ymax+Amax,rad/8),(Ymax+Amax,η*γ/32),(lh*Ymax,γ/8),
      (2/η*Amax*(1/D+lc),δ/8)]
  have hlimits : ∀ a∈limits, 0 < a.2 := by
    intro a aa
    simp [limits] at aa
    rcases aa with e|e|e|e <;> subst a <;> positivity
  obtain ⟨ε,hε,he⟩ := small_parameter limits hlimits
  have heTube : ε*(Ymax+Amax) ≤ rad/8 := by
    simpa [abs_of_nonneg (add_nonneg hYmax hA)] using he (Ymax+Amax,rad/8) (by simp [limits])
  have heMargin : ε*(Ymax+Amax) ≤ η*γ/32 := by
    simpa [abs_of_nonneg (add_nonneg hYmax hA)] using he (Ymax+Amax,η*γ/32) (by simp [limits])
  have hePhase : ε*lh*Ymax ≤ γ/8 := by
    have h1 := he (lh*Ymax,γ/8) (by simp [limits])
    rw [abs_of_nonneg (mul_nonneg hlh hYmax)] at h1
    nlinarith only [h1]
  have heOut : ε*(2/η*Amax*(1/D+lc)) ≤ δ/8 := by
    have h1 := he (2/η*Amax*(1/D+lc),δ/8) (by simp [limits])
    rw [abs_of_nonneg (by positivity : 0 ≤ 2/η*Amax*(1/D+lc))] at h1
    exact h1
  let F := compiledScannerMap g h G pl γ ε D
  have hcmp := compiledScanner_compiles ha hb g h G pl γ ε D hθ
  have hcmp' : Compiles α (16*(m+1)+2*G.knots.length+scannerCost ps) F := by
    dsimp [F]; rw [hgcost,hhcost,hpl] at hcmp
    convert hcmp using 1 <;> omega
  obtain ⟨N,hN,hEq⟩ := hcmp' K hK
  refine ⟨N,hN,?_⟩
  intro z hz
  let x := z.1
  let y := z.2
  let X := D*x
  let loaded := loader g.run h.run (X,ε*y)
  let q := loaded.1
  let p := loaded.2
  have hy : |y| ≤  Ymax := hyb z hz
  have hxdom := hKdom z hz
  have hx0 : 0 ≤ X := mul_nonneg hD.le hxdom.1
  have hx1 : X ≤ startX P m+P := by rw [←hspan]; exact mul_le_of_le_one_right hD.le hxdom.2
  have hphase : |p-(loader g.run h.run (X,0)).2| ≤ γ/8 := by
    have h1 := loaded_phase_stable g h X (ε*y)
    rw [abs_mul,abs_of_pos hε] at h1
    have h2 := mul_le_mul_of_nonneg_left hy (mul_nonneg hlh hε.le)
    dsimp [p,loaded]
    have h3 : lh*(ε*|y|) ≤ γ/8 := by nlinarith only [h2,hePhase]
    exact h1.trans h3
  have hF : N.eval α z=F (x,y) := by simpa [x,y] using hEq hz
  rw [hF]
  rcases locate_row hP m hx0 hx1 with ⟨i,hi,hX,hX'⟩|⟨i,hi,hX,hX'⟩
  · let p0 := startP P i+turnSign i*(X-startX P i)
    have hcenter := layout_core_center code hi hη hP hηcode X hX hX'
    have hp0 : 0 ≤ p0 ∧ p0 ≤ P := by
      rcases turnSign_cases i with h|h <;> simp [p0,startP,h] <;> constructor <;> linarith
    have hpclose : |p-p0| ≤ γ/8 := by simpa [g,h,p0,hcenter] using hphase
    have hp' : -γ/2 ≤ p ∧ p ≤ P+γ/2 := by
      obtain ⟨b,c⟩ := abs_le.mp hpclose
      constructor <;> linarith [hp0.1,hp0.2]
    have hq0 : q=code i+η*(X-startX P i)+ε*y := by
      dsimp [q,loaded,loader,g]
      rw [layoutG_core code hi hη hP hηcode X hX hX']; ring
    have hqclose : |q-code i|+ε*Amax ≤ rad/2 := by
      rw [hq0,show code i+η*(X-startX P i)+ε*y-code i=η*(X-startX P i)+ε*y by ring]
      have hq1 := abs_add_le (η*(X-startX P i)) (ε*y)
      rw [abs_of_nonneg (mul_nonneg hη.le (sub_nonneg.mpr hX)),abs_mul,abs_of_pos hε] at hq1
      have hmul := mul_le_mul_of_nonneg_left hy hε.le
      have hmul' := mul_le_mul_of_nonneg_left (show X-startX P i ≤ P by linarith) hη.le
      linarith only [hq1,hmul,hmul',heTube,hηsmall,hrad]
    obtain ⟨A,hscan,hAbound,hAerror⟩ := scanner_row pl (code i) p q rad γ ε tol i hε.le
      (by rw [hpl]; exact hqclose) (by
        intro t ht v hv'
        have hB := B_le_scannerAmplitude ps t.spec (by rw [←hpl]; exact List.mem_map.mpr ⟨t,ht,rfl⟩)
        have hm := mul_le_mul_of_nonneg_left hB hε.le
        exact hrow t ht i (by omega) v p ε hv' hp'.1 hp'.2 hε.le (by nlinarith only [heTube,hm,hYmax, mul_nonneg hε.le hYmax,hrad]))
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
    let κ := (turnSign i-1)/η
    have habsκ : |κ| ≤  2/η := by
      dsimp [κ]; rw [abs_div,abs_of_pos hη]
      apply div_le_div_of_nonneg_right _ hη.le
      rcases turnSign_cases i with hh|hh <;> norm_num [hh]
    have habsv : |κ*(ε*A)| ≤ (2/η)*(ε*Amax) := by
      rw [abs_mul,abs_mul,abs_of_pos hε]
      gcongr
    have hvsmall : |κ*(ε*A)| ≤ γ/4 := by
      have hmul := mul_le_mul_of_nonneg_left heMargin (show 0 ≤ 2/η by positivity)
      have he' : 2/η*(η*γ/32)=γ/16 := by field_simp; ring
      rw [he'] at hmul
      nlinarith only [habsv,hmul,mul_nonneg (show 0 ≤ 2/η by positivity) (mul_nonneg hε.le hYmax),hg]
    have hunload : unloader g.run h.run (scanner pl γ ε loaded)=(X-κ*(ε*A),ε*(y+turnSign i*A)) := by
      change unloader g.run h.run (scanner pl γ ε (q,p))=_
      rw [hscan]
      by_cases hA0 : A=0
      · subst A
        simp only [mul_zero,add_zero,sub_zero]
        exact unloader_loader _ _ _
      have hpguard : ¬ (|p| ≤ γ/2 ∨ |p-P| ≤ γ/2) := by
        intro hpg
        have hh := scanner_at_end pl γ ε q p (fun t ht => hend t ht q p ε hpg)
        rw [hscan] at hh
        have he0 := congrArg Prod.fst hh
        dsimp at he0
        exact hA0 ((mul_eq_zero.mp (show ε*A=0 by linarith [he0])).resolve_left hε.ne')
      have hp0margin : γ/4 ≤ p0 ∧ p0 ≤ P-γ/4 := by
        have hh := abs_le.mp hpclose
        constructor
        · by_contra! bad
          exact hpguard (Or.inl (abs_le.mpr ⟨by linarith [hp0.1,hh.1],by linarith [hh.2]⟩))
        · by_contra! bad
          exact hpguard (Or.inr (abs_le.mpr ⟨by linarith [hh.1],by linarith [hp0.2,hh.2]⟩))
      obtain ⟨hxx,hxx'⟩ := core_margin i hp0margin.1 hp0margin.2
      have hm1 : |ε*y|+|ε*A| ≤ η*(γ/4) := by
        rw [abs_mul,abs_mul,abs_of_pos hε]
        have he1 := mul_le_mul_of_nonneg_left hy hε.le
        have he2 := mul_le_mul_of_nonneg_left hAbound hε.le
        nlinarith only [he1,he2,heMargin,mul_nonneg hη.le hg.le]
      have hh := core_unload_margin code hi hη hP hηcode X (ε*y) (ε*A)
        (show 0 ≤ γ/4 by positivity) hxx hxx' hm1 hvsmall
      change unloader g.run h.run (q+ε*A,p)=_
      rw [show (X-κ*(ε*A),ε*(y+turnSign i*A))=(X-κ*(ε*A),ε*y+turnSign i*(ε*A)) by apply Prod.ext <;> dsimp <;> ring]
      exact hh
    let X' := X-κ*(ε*A)
    have hout : F (x,y)=(X'/D,y+turnSign i*A+G.run X') := by
      apply scannerMap_output hD.ne' hε.ne'
      exact hunload
    rw [hout]
    have htarg := hcore i hi x hX hX'
    change target x=G.run X+turnSign i*scannerValue ps 0 i p0 at htarg
    have hgerr : |G.run X'-G.run X| ≤  lc*|X'-X| := G.lipschitz_est X' X
    have hXerr : |X'-X| ≤  2/η*(ε*Amax) := by
      dsimp [X']; rw [show X-κ*(ε*A)-X= -(κ*(ε*A)) by ring,abs_neg]; exact habsv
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
  · have hcenter := layout_gap_center code hi hη hP hηcode X hX hX'
    have hpclose : |p-startP P (i+1)| ≤ γ/8 := by simpa [g,h,hcenter] using hphase
    have hg0 : |p| ≤ γ/2 ∨ |p-P| ≤ γ/2 := by
      rcases startP_ends P (i+1) with h|h <;> rw [h] at hpclose
      · simp only [sub_zero] at hpclose
        exact Or.inl (hpclose.trans (by linarith))
      · exact Or.inr (hpclose.trans (by linarith))
    have hs := scanner_at_end pl γ ε q p (fun t ht => hend t ht q p ε hg0)
    have hunload : unloader g.run h.run (scanner pl γ ε loaded)=(X,ε*y) := by
      change unloader g.run h.run (scanner pl γ ε (q,p))=_
      rw [hs]
      exact unloader_loader _ _ _
    have hout : F (x,y)=(X/D,y+G.run X) := by
      apply scannerMap_output hD.ne' hε.ne'
      exact hunload
    change planeError (F (x,y)) (x,y+target x)<δ
    rw [hout,hgap i hi x hX hX',show X/D=x by dsimp [X]; field_simp]
    simpa [planeError,X] using hd

end CW2
