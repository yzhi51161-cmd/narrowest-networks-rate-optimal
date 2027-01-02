import CW2.MatchedOutput

noncomputable section
namespace CW2.Grouped
open CW2.CodeSwitch

set_option maxHeartbeats 3000000 in
/-- Assemble actual cyclic code switches, the finite ideal raw maps and
static spline, then replace compilers by compact-uniform approximants. -/
theorem assemble_grouped_matched {α : ℝ} (ha : 0 < α) (hb : α <1)
    (m : ℕ) (P D d0 : ℝ) (hP : 0 < P) (hD : 0 < D) (hd0 : 0 < d0) (hspan : D=startX P m+P)
    (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (hQ : ∀i < m,d0 ≤ Q (i+1)-Q i)
    (hclose : ∀g i, i ≤ m → |C g i-Q i| ≤ ((1-α)*d0/16)/4)
    (G J M0 : HingeSum) (hsplit : ∀ t, G.run t=J.run t+M0.run t)
    (hloaders : ∀ η > 0, (∀ i < m,C 0 i+η*P<C 0 (i+1)) →
      ∃ S : RowLoader α η P (C 0) m,
        ∀ Y ≥ 0, ∀ τ > 0, ∃ r > 0, ∀ ε > 0, ε<r →
          ∃ W : Reversible α, W.cost=3*m ∧
            ∀ X∈Set.Icc 0 (startX P m+P), ∀ y, |y|≤Y →
              dist (W.I (S.tail.net.F (X,ε*y))) (X,ε*(y+J.run X))≤ε*τ)
    (U : ℕ→ℝ→ℝ) (target : ℝ→ℝ) (cap : ℕ) (lip : ℝ) (hlip : 0 ≤ lip)
    (hLip : ∀i ≤ m,∀p q,|U i p-U i q| ≤ lip* |p-q|)
    (hcore : ∀ i ≤ m, ∀ x : ℝ, startX P i ≤ D*x → D*x ≤ startX P i+P →
       target x=G.run (D*x)+turnSign i*U i (startP P i+turnSign i*(D*x-startX P i)))
    (hgap : ∀ i < m, ∀ x : ℝ, startX P i+P ≤ D*x → D*x ≤ startX P (i+1) → target x=G.run (D*x))
    (hprep : ∀ δ>0, Nonempty (Prepared α P δ lip m cap C U)) :
    ApproximatesShear α (20*m+2*M0.knots.length+cap) target := by
  intro K hK hKdom δ hd
  obtain ⟨prep⟩ := hprep δ hd
  obtain ⟨T,hTc,hTrow,hcycle⟩ := cycle7_exists ha hb hd0 Q C m hQ hclose
  let γ := prep.gamma
  let rad := min prep.rad (d0/4)
  let ps := prep.specs
  let base := prep.base
  let B := prep.bound
  let Amax := ampSum ps 7+B
  have hg : 0 < γ := prep.gamma_pos
  have hgδ : lip*γ ≤ δ/16 := prep.gamma_error
  have hrad : 0 < rad := lt_min prep.rad_pos (by positivity)
  have hrad' : rad ≤ prep.rad := min_le_left _ _
  have hradSwitch : rad/2 ≤ d0/8 := by linarith [min_le_right prep.rad (d0/4)]
  have hAmp : 0 ≤ ampSum ps 7 := ampSum_nonneg prep.amp_nonneg
  have hB : 0 ≤ B := prep.bound_nonneg
  have hA : 0 ≤ Amax := add_nonneg hAmp hB
  have hrow : ∀ g <7, ∀ i ≤ m, ∀ q p ε,
      |q-C g i| ≤ rad/2 → -γ/2 ≤ p → p ≤ P+γ/2 → 0 ≤ ε → ε*ampSum ps 7 ≤ rad/2 →
      ∃ u, (ps g).raw ε (q,p)=(q+ε*u,p) ∧ |u| ≤ (ps g).amp ∧
        |u-(ps g).expected i p| ≤ δ/128 := by
    intro g hg i hi q p ε hq hp hp' hε he
    exact prep.row g hg i hi q p ε (by linarith) hp hp' hε (by linarith)
  have hc : ∀ i < m, C 0 i < C 0 (i+1) := by
    intro i hi
    have h1 := (abs_le.mp (hclose 0 i (by omega))).2
    have h2 := (abs_le.mp (hclose 0 (i+1) (by omega))).1
    nlinarith only [h1,h2,hQ i hi,hd0,mul_pos ha hd0]
  obtain ⟨η,hη,hηsmall,hηcode⟩ := choose_row_slope hP (show 0 < rad/8 by positivity) (C 0) m hc
  obtain ⟨S,hmatch⟩ := hloaders η hη hηcode
  obtain ⟨rChart,M,hChart,hM,hun⟩ := detour_unload_ready S hP (show 0 < γ/4 by positivity)
  let lc := slopeBudget G
  have hlc : 0 ≤ lc := slopeBudget_nonneg G
  obtain ⟨Y,hY⟩ := (hK.image (continuous_abs.comp continuous_snd)).bddAbove
  let Ymax := max 0 Y
  have hYmax : 0 ≤ Ymax := le_max_left _ _
  have hyb : ∀ z∈K, |z.2| ≤  Ymax := fun z hz =>
    (hY (Set.mem_image_of_mem (fun z : Point => |z.2|) hz)).trans (le_max_right _ _)
  let qTol := 1+1/D+slopeBudget M0
  have hM0 : 0≤slopeBudget M0 := slopeBudget_nonneg M0
  have hqTol : 0<qTol := by dsimp [qTol]; positivity
  let τ := δ/(16*qTol)
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hτbound : τ*(1+1/D+slopeBudget M0)=δ/16 := by
    change δ/(16*qTol)*qTol=δ/16
    field_simp [hqTol.ne']
  obtain ⟨rMatch,hrMatch,hMatch⟩ := hmatch (Ymax+Amax) (add_nonneg hYmax hA) τ hτ
  let box : Set Point := Set.Icc 0 D ×ˢ Set.Icc (-1) 1
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  let μ := min (rad/8) (γ/8)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  obtain ⟨rLoad,hrLoad,hLoad⟩ := (Metric.uniformContinuousOn_iff.mp
    (hbox.uniformContinuousOn_of_continuous S.tail.net.contF.continuousOn)) μ hμ
  let limits : List (ℝ×ℝ) :=
    [(Ymax+1,1),(Ymax,rLoad),(Amax,rad/8),
      (Ymax+(M+1)*Amax,rChart),(M*Amax*(1/D+lc),δ/8),(1,rMatch),(M*Amax,γ/8)]
  have hlimits : ∀ a∈limits, 0 < a.2 := by
    intro a aa
    simp [limits] at aa
    rcases aa with e|e|e|e|e|e|e <;> subst a <;> positivity
  obtain ⟨ε,hε,_,he⟩ := choose_small_scale limits hlimits
  have heUnit : ε*(Ymax+1) <1 := by
    simpa [abs_of_nonneg (show 0 ≤ Ymax+1 by linarith)] using he (Ymax+1,1) (by simp [limits])
  have heLoad : ε*Ymax < rLoad := by
    simpa [abs_of_nonneg hYmax] using he (Ymax,rLoad) (by simp [limits])
  have heTube : ε*Amax < rad/8 := by
    simpa [abs_of_nonneg hA] using he (Amax,rad/8) (by simp [limits])
  have heChart : ε*(Ymax+(M+1)*Amax) < rChart := by
    simpa [abs_of_nonneg (by positivity : 0 ≤ Ymax+(M+1)*Amax)] using
      he (Ymax+(M+1)*Amax,rChart) (by simp [limits])
  have heOut : ε*(M*Amax*(1/D+lc)) ≤ δ/8 := by
    have hh := he (M*Amax*(1/D+lc),δ/8) (by simp [limits])
    rw [abs_of_nonneg (by positivity : 0 ≤ M*Amax*(1/D+lc))] at hh
    exact hh.le
  have heMatch : ε<rMatch := by simpa using he (1,rMatch) (by simp [limits])
  have heMargin : ε*(M*Amax)<γ/8 := by
    simpa [abs_of_nonneg (mul_nonneg hM hA)] using he (M*Amax,γ/8) (by simp [limits])
  have heOne : ε≤1 := by nlinarith [mul_nonneg hε.le hYmax]
  obtain ⟨W,hW,hWmatch⟩ := hMatch ε hε heMatch
  let F0 := detourMap S.tail.net G T ps base ε D
  let F := matchedMap S.tail.net W M0 T ps base ε D
  have hcmp := matchedMap_compiles ha hb S.tail.net W M0 T ps base ε D m hTc (fun g hg => prep.compiler g hg ε)
  have hcmp' : ApproxCompiles α (20*m+2*M0.knots.length+cap) F := by
    dsimp [F]; rw [S.cost,hW] at hcmp
    apply approxCompiles_mono hcmp
    have := prep.cost_bound
    dsimp [ps,base]
    omega
  obtain ⟨N,hN,hEq⟩ := hcmp'.actual K hK (δ/8) (by positivity)
  refine ⟨N,hN,?_⟩
  intro z hz
  let x := z.1
  let y := z.2
  let X := D*x
  let loaded := S.tail.net.F (X,ε*y)
  let q := loaded.1
  let p := loaded.2
  have hy : |y| ≤ Ymax := hyb z hz
  have hxdom := hKdom z hz
  have hx0 : 0 ≤ X := mul_nonneg hD.le hxdom.1
  have hx1 : X ≤ startX P m+P := by rw [←hspan]; exact mul_le_of_le_one_right hD.le hxdom.2
  have hYabs : |ε*y| ≤ ε*Ymax := by rw [abs_mul,abs_of_pos hε]; exact mul_le_mul_of_nonneg_left hy hε.le
  have hYone : |ε*y| ≤ 1 := by nlinarith
  have hxD : X ≤ D := by rw [hspan]; exact hx1
  have hz1 : (X,ε*y)∈box := ⟨⟨hx0,hxD⟩,abs_le.mp hYone⟩
  have hz0 : (X,(0:ℝ))∈box := ⟨⟨hx0,hxD⟩,by norm_num⟩
  have hdist : dist loaded (S.tail.net.F (X,0)) < μ := by
    apply hLoad _ hz1 _ hz0
    simp only [Prod.dist_eq,Real.dist_eq,sub_self,abs_zero,sub_zero]
    rw [max_eq_right (abs_nonneg (ε*y))]
    exact hYabs.trans_lt heLoad
  simp only [Prod.dist_eq,Real.dist_eq] at hdist
  have hqcenter : |q-(S.tail.net.F (X,0)).1| ≤ rad/8 :=
    ((le_max_left _ _).trans hdist.le).trans (min_le_left _ _)
  have hphase : |p-(S.tail.net.F (X,0)).2| ≤ γ/8 :=
    ((le_max_right _ _).trans hdist.le).trans (min_le_right _ _)
  have hIdeal : ∃ X' Y', X'∈Set.Icc 0 D ∧ |Y'|≤Ymax+Amax ∧
      S.tail.net.I (groupedScanner T ps base ε loaded)=(X',ε*Y') ∧
      |(F0 (x,y)).1-x|+|(F0 (x,y)).2-(y+target x)| < δ/2 := by
    rcases locate_row hP m hx0 hx1 with ⟨i,hi,hX,hX'⟩|⟨i,hi,hX,hX'⟩
    · let p0 := startP P i+turnSign i*(X-startX P i)
      have hcenter := S.core hi X ⟨hX,hX'⟩
      have hp0 : 0 ≤ p0 ∧ p0 ≤ P := by
        rcases turnSign_cases i with h|h <;> simp [p0,startP,h] <;> constructor <;> linarith
      have hpclose : |p-p0| ≤ γ/8 := by simpa [rowCenter,p0,hcenter] using hphase
      have hp' : -γ/2 ≤ p ∧ p ≤ P+γ/2 := by
        obtain ⟨b,c⟩ := abs_le.mp hpclose
        constructor <;> linarith [hp0.1,hp0.2]
      have hq0 : |q-(C 0 i+η*(X-startX P i))| ≤ rad/8 := by
        simpa [hcenter,rowCenter] using hqcenter
      have hqclose : |q-C 0 i|+ε*Amax ≤ rad/2 := by
        have hh := abs_add_le (q-(C 0 i+η*(X-startX P i))) (η*(X-startX P i))
        rw [show q-(C 0 i+η*(X-startX P i))+η*(X-startX P i)=q-C 0 i by ring,
          abs_of_nonneg (mul_nonneg hη.le (sub_nonneg.mpr hX))] at hh
        have hm := mul_le_mul_of_nonneg_left (show X-startX P i ≤ P by linarith) hη.le
        linarith only [hq0,hh,hm,heTube,hηsmall,hrad]
      obtain ⟨A,hscan,hAbound,hAerror⟩ := groupedScanner_row T ps C base ε γ P rad (d0/8) (δ/128) B (U i p) (δ/128) m i q p hi hε.le prep.amp_nonneg hradSwitch
        (by dsimp [Amax] at hqclose; nlinarith [mul_nonneg hε.le hB]) hp'.1 hp'.2 hTrow hrow
        (prep.static_bound p hp'.1 hp'.2) (prep.static_error i hi p hp'.1 hp'.2)
      have hL := hLip i hi p p0
      have hAideal : |A-U i p0| ≤ δ/4 := by
        have h1 := abs_sub_le A (U i p) (U i p0)
        have hm := mul_le_mul_of_nonneg_left hpclose hlip
        linarith only [h1,hAerror,hL,hm,hgδ,hd]
      obtain ⟨X',hXerr,hXdom,hunload⟩ : ∃ X' : ℝ, |X'-X| ≤ M*(ε*Amax) ∧
          X'∈Set.Icc 0 D ∧
          S.tail.net.I (groupedScanner T ps base ε loaded)=(X',ε*(y+turnSign i*A)) := by
        change ∃ X' : ℝ, |X'-X| ≤ M*(ε*Amax) ∧ X'∈Set.Icc 0 D ∧
          S.tail.net.I (groupedScanner T ps base ε (q,p))=(X',ε*(y+turnSign i*A))
        rw [hscan]
        by_cases hA0 : A=0
        · subst A
          refine ⟨X,by simp; positivity,⟨hx0,hxD⟩,?_⟩
          simp only [mul_zero,add_zero]
          exact S.tail.net.left _
        have hpguard : ¬ (p ≤ γ/2 ∨ P-γ/2 ≤ p) := by
          intro hpg
          have hh := groupedScanner_exterior T ps base ε q p hcycle (fun g hg q => prep.exterior g hg q p ε hpg) (prep.static_exterior p hpg)
          rw [hscan] at hh
          have he0 := congrArg Prod.fst hh
          dsimp at he0
          exact hA0 ((mul_eq_zero.mp (show ε*A=0 by linarith [he0])).resolve_left hε.ne')
        have hp0margin : γ/4 ≤ p0 ∧ p0 ≤ P-γ/4 := by
          have hh := abs_le.mp hpclose
          constructor
          · by_contra! bad; exact hpguard (Or.inl (by linarith [hh.2]))
          · by_contra! bad; exact hpguard (Or.inr (by linarith [hh.1]))
        obtain ⟨hxx,hxx'⟩ := core_margin i hp0margin.1 hp0margin.2
        have hsmall : |ε*y|+(M+1)* |ε*A| < rChart := by
          rw [abs_mul,abs_mul,abs_of_pos hε]
          have h1 := mul_le_mul_of_nonneg_left hy hε.le
          have h2 := mul_le_mul_of_nonneg_left hAbound (show 0 ≤ (M+1)*ε by positivity)
          nlinarith only [h1,h2,heChart]
        obtain ⟨X',he,hU⟩ := hun i hi X ⟨hxx,hxx'⟩ (ε*y) (ε*A) hsmall
        refine ⟨X',?_,?_,?_⟩
        · rw [abs_mul,abs_of_pos hε] at he
          exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAbound hε.le) hM)
        · have hh : |X'-X|≤M*(ε*Amax) := by
            rw [abs_mul,abs_of_pos hε] at he
            exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAbound hε.le) hM)
          have hh' := abs_le.mp hh
          have hleft : 0≤startX P i := by unfold startX; positivity
          have hright : startX P i+P≤D := by
            rw [hspan]
            unfold startX
            have hiR : (i:ℝ) ≤ (m:ℝ) := by exact_mod_cast hi
            have hm := mul_le_mul_of_nonneg_right hiR (show 0≤P+1 by positivity)
            linarith
          exact ⟨by nlinarith only [hh'.1,heMargin,hxx,hleft,hg],
            by nlinarith only [hh'.2,heMargin,hxx',hright,hg]⟩
        · change S.tail.net.I (q+ε*A,p)=_
          rw [show ε*(y+turnSign i*A)=ε*y+turnSign i*(ε*A) by ring]
          exact hU
      have hout : F0 (x,y)=(X'/D,y+turnSign i*A+G.run X') := by
        apply detourMap_output hD.ne' hε.ne'
        exact hunload
      refine ⟨X',y+turnSign i*A,hXdom,?_,hunload,?_⟩
      · have hh := abs_add_le y (turnSign i*A)
        rw [abs_mul,show |turnSign i|=1 by rcases turnSign_cases i with h|h <;> simp [h],one_mul] at hh
        linarith
      rw [hout]
      have htarg := hcore i hi x hX hX'
      change target x=G.run X+turnSign i*U i p0 at htarg
      have hgerr : |G.run X'-G.run X| ≤  lc* |X'-X| := G.lipschitz_est X' X
      have hsum : |X'/D-x|+|y+turnSign i*A+G.run X'-(y+target x)| < δ/2 := by
        have hXdiv : |X'/D-x|=|X'-X|/D := by
          rw [show X'/D-x=(X'-X)/D by dsimp [X];field_simp <;> ring,abs_div,abs_of_pos hD]
        have hYdiff :
            |y+turnSign i*A+G.run X'-(y+target x)| ≤
            |A-U i p0|+|G.run X'-G.run X| := by
          rw [htarg,show y+turnSign i*A+G.run X'-(y+(G.run X+turnSign i*U i p0))=
            turnSign i*(A-U i p0)+(G.run X'-G.run X) by ring]
          have hh := abs_add_le (turnSign i*(A-U i p0)) (G.run X'-G.run X)
          rw [abs_mul,show |turnSign i|=1 by rcases turnSign_cases i with h|h <;> simp [h],one_mul] at hh
          exact hh
        have hbound := mul_le_mul_of_nonneg_right hXerr (show 0 ≤ 1/D+lc by positivity)
        rw [hXdiv]
        have hh : |X'-X|/D+lc* |X'-X| = |X'-X| * (1/D+lc) := by ring
        nlinarith only [hbound,heOut,hgerr,hYdiff,hAideal,hh,hd]
      simpa [shearY,x,y] using hsum
    · have hcenter := S.oldGap i hi X ⟨hX,hX'⟩
      have hg0 : p ≤ γ/2 ∨ P-γ/2 ≤ p := by
        obtain ⟨h1,h2⟩ := abs_le.mp hphase
        rcases hcenter with hh|hh
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hs := groupedScanner_exterior T ps base ε q p hcycle (fun g hg q => prep.exterior g hg q p ε hg0) (prep.static_exterior p hg0)
      have hunload : S.tail.net.I (groupedScanner T ps base ε loaded)=(X,ε*y) := by
        change S.tail.net.I (groupedScanner T ps base ε (q,p))=_
        rw [hs]
        exact S.tail.net.left _
      have hout : F0 (x,y)=(X/D,y+G.run X) := by
        apply detourMap_output hD.ne' hε.ne'
        exact hunload
      refine ⟨X,y,⟨hx0,hxD⟩,by linarith,hunload,?_⟩
      change |(F0 (x,y)).1-x|+|(F0 (x,y)).2-(y+target x)| < δ/2
      rw [hout,hgap i hi x hX hX',show X/D=x by dsimp [X]; field_simp]
      change |x-x|+|y+G.run X-(y+G.run X)|<δ/2
      simp only [sub_self,abs_zero,add_zero]
      linarith


  obtain ⟨X',Y',hX',hY',hu,hE0⟩ := hIdeal
  let Z := W.I (groupedScanner T ps base ε loaded)
  have hZ : dist Z (X',ε*(Y'+J.run X'))≤ε*τ := by
    have hZ0 := hWmatch X' (by rwa [←hspan]) Y' hY'
    have hh : S.tail.net.F (X',ε*Y')=groupedScanner T ps base ε loaded := by
      rw [←hu,S.tail.net.right]
    rw [hh] at hZ0
    exact hZ0
  have hF0 : F0 (x,y)=(X'/D,Y'+G.run X') := detourMap_output hD.ne' hε.ne' _ _ _ _ _ x y X' Y' hu
  have hF : F (x,y) = (Z.1/D,Z.2/ε+M0.run Z.1) := matchedMap_output hD.ne' hε.ne' _ _ _ _ _ _ x y Z rfl
  have hNew := matched_output_error hD hε heOne hτ G J M0 hsplit Z hZ
  have hNew' : |(F (x,y)).1-(F0 (x,y)).1|+
      |(F (x,y)).2-(F0 (x,y)).2|≤δ/16 := by
    rw [hF,hF0,←hτbound]
    exact hNew
  have hIdeal : |(F (x,y)).1-x|+|(F (x,y)).2-(y+target x)| < 3*δ/4 := by
    have h1 := abs_sub_le (F (x,y)).1 (F0 (x,y)).1 x
    have h2 := abs_sub_le (F (x,y)).2 (F0 (x,y)).2 (y+target x)
    linarith only [hNew',hE0,h1,h2,hd]
  obtain ⟨hEx,hEy⟩ := hEq z hz
  have hzEq : z=(x,y) := by rfl
  rw [hzEq] at hEx hEy
  have h1 := abs_sub_le (N.eval α z).1 (F (x,y)).1 x
  have h2 := abs_sub_le (N.eval α z).2 (F (x,y)).2 (y+target x)
  have hsum : |(N.eval α z).1-x|+|(N.eval α z).2-(y+target x)| < δ := by
    change |(N.eval α z).1-(F (x,y)).1| < δ/8 at hEx
    change |(N.eval α z).2-(F (x,y)).2| < δ/8 at hEy
    linarith only [hEx,hEy,h1,h2,hIdeal,hd]
  exact (planeError_le_sum _ _).trans_lt (by simpa [shearY,x,y] using hsum)

end CW2.Grouped
