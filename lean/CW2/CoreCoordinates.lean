import CW2.Layout

noncomputable section
namespace CW2

def layoutG (η P : ℝ) (C : ℕ → ℝ) (m : ℕ) := codeSpline 0 (C 0) (rowLegs η P C m)
def layoutH (η P : ℝ) (C : ℕ → ℝ) (m : ℕ) := phaseSpline 0 (C 0) 0 (rowLegs η P C m)

theorem layoutG_core {η P : ℝ} (C : ℕ → ℝ) {m i : ℕ} (hi : i≤m)
    (hη : 0 < η) (hP : 0 < P) (hg : ∀ j<m, C j+η*P < C (j+1))
    (X : ℝ) (hx : startX P i ≤ X) (hx' : X ≤ startX P i+P) :
    (layoutG η P C m).run X = C i+η*(X-startX P i) := by
  let pre := prefixLegs η P C i
  let s := coreLeg η P i
  obtain ⟨post,hpost⟩ := rowLegs_core η P C hi
  have hxpos : ∀ w ∈ pre++s::post, 0 < w.dx := by
    intro w hw; exact (rowLegs_pos m hη hP hg w (hpost.symm ▸ hw)).1
  obtain ⟨hp1,hp2,_⟩ := prefix_sums η P C i
  change xLen pre = _ at hp1
  change qLen pre = _ at hp2
  have hc := codeSpline_on 0 (C 0) X pre s post hxpos
    (by simpa [hp1] using hx) (by simpa [hp1,s,coreLeg] using hx')
  change (codeSpline _ _ _).run _ = _
  rw [hpost,hc,hp1,hp2]
  dsimp [s,coreLeg]; field_simp [hP.ne']; ring

theorem layoutH_core {η P : ℝ} (C : ℕ → ℝ) {m i : ℕ} (hi : i≤m)
    (hη : 0 < η) (hP : 0 < P) (hg : ∀ j<m, C j+η*P < C (j+1))
    (q : ℝ) (hq : C i ≤ q) (hq' : q ≤ C i+η*P) :
    (layoutH η P C m).run q =
      startP P i-startX P i+((turnSign i-1)/η)*(q-C i) := by
  let pre := prefixLegs η P C i
  let s := coreLeg η P i
  obtain ⟨post,hpost⟩ := rowLegs_core η P C hi
  have hqpos : ∀ w ∈ pre++s::post, 0 < w.dq := by
    intro w hw; exact (rowLegs_pos m hη hP hg w (hpost.symm ▸ hw)).2
  obtain ⟨hp1,hp2,hp3⟩ := prefix_sums η P C i
  change xLen pre = _ at hp1
  change qLen pre = _ at hp2
  change pLen pre = _ at hp3
  have hc := phaseSpline_on 0 (C 0) 0 q pre s post hqpos
    (by rw [hp2]; linarith) (by rw [hp2]; dsimp [s,coreLeg]; linarith)
  change (phaseSpline _ _ _ _).run _ = _
  rw [hpost,hc,hp1,hp2,hp3]
  dsimp [s,coreLeg]; field_simp [hP.ne',hη.ne']; ring

/-- Exact perturbation/unloading on the actual two core intervals (in X
and in the code coordinate), not only along the central curve. -/
theorem core_unload_horizontal {η P : ℝ} (C : ℕ → ℝ) {m i : ℕ} (hi : i≤m)
    (hη : 0 < η) (hP : 0 < P) (hg : ∀ j<m, C j+η*P < C (j+1)) (X Y v : ℝ)
    (hx : X∈Set.Icc (startX P i) (startX P i+P))
    (hx' : X-((turnSign i-1)/η)*v ∈ Set.Icc (startX P i) (startX P i+P))
    (hq : Y+(layoutG η P C m).run X ∈ Set.Icc (C i) (C i+η*P))
    (hq' : Y+(layoutG η P C m).run X + v ∈ Set.Icc (C i) (C i+η*P)) :
    let g := (layoutG η P C m).run
    let h := (layoutH η P C m).run
    unloader g h ((loader g h (X,Y)).1+v,(loader g h (X,Y)).2) =
      (X-((turnSign i-1)/η)*v,Y+turnSign i*v) := by
  dsimp only
  have hh :
      (layoutH η P C m).run (Y+(layoutG η P C m).run X+v) =
        (layoutH η P C m).run (Y+(layoutG η P C m).run X)+((turnSign i-1)/η)*v := by
    rw [layoutH_core C hi hη hP hg _ hq'.1 hq'.2,layoutH_core C hi hη hP hg _ hq.1 hq.2]
    ring
  have hhg : (layoutG η P C m).run (X-((turnSign i-1)/η)*v) =
      (layoutG η P C m).run X - η*((turnSign i-1)/η)*v := by
    rw [layoutG_core C hi hη hP hg _ hx'.1 hx'.2,layoutG_core C hi hη hP hg _ hx.1 hx.2]
    ring
  rw [loader_local_displacement _ _ _ _ _ _ _ hh hhg]
  field_simp [hη.ne']; ring

theorem layout_core_center {η P : ℝ} (C : ℕ → ℝ) {m i : ℕ} (hi : i≤m)
    (hη : 0 < η) (hP : 0 < P) (hg : ∀ j<m, C j+η*P < C (j+1))
    (X : ℝ) (hx : startX P i ≤ X) (hx' : X ≤ startX P i+P) :
    (loader (layoutG η P C m).run (layoutH η P C m).run (X,0)).2 =
      startP P i + turnSign i * (X-startX P i) := by
  simp only [loader,zero_add,layoutG_core C hi hη hP hg X hx hx']
  rw [layoutH_core C hi hη hP hg _
    (by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hx)])
    (by nlinarith [mul_nonneg hη.le (show 0 ≤ startX P i + P - X by linarith)])]
  field_simp [hη.ne']; ring

theorem layout_gap_center {η P : ℝ} (C : ℕ → ℝ) {m i : ℕ} (hi : i<m)
    (hη : 0 < η) (hP : 0 < P) (hg : ∀ j<m, C j+η*P < C (j+1))
    (X : ℝ) (hx : startX P i + P ≤ X) (hx' : X ≤ startX P (i+1)) :
    (loader (layoutG η P C m).run (layoutH η P C m).run (X,0)).2 =
      startP P (i+1) := by
  let pre := prefixLegs η P C i ++ [coreLeg η P i]
  let d := joinLeg η P C i
  obtain ⟨post,he⟩ := rowLegs_join η P C hi
  have hpos : ∀ w ∈ pre++d::post, 0 < w.dx ∧ 0 < w.dq := by
    intro w hw; apply rowLegs_pos m hη hP hg w; rw [he]; exact hw
  obtain ⟨hx0,_,hp0⟩ := prefix_sums η P C i
  have hx1 : xLen pre = startX P i+P := by
    simpa [pre,xLen,coreLeg] using congrArg (fun u : ℝ => u+P) hx0
  have hp1 : pLen pre = startP P (i+1) := by
    rw [startP_step]; simpa [pre,pLen,coreLeg] using congrArg (fun u : ℝ => u+turnSign i*P) hp0
  let t := X - (startX P i + P)
  have ht : 0 ≤ t := sub_nonneg.mpr hx
  have ht' : t ≤ 1 := by dsimp [t]; rw [startX_succ] at hx'; linarith
  have hs := congrArg Prod.snd (serpentine_on 0 (C 0) 0 t pre d post
    (fun w hw => (hpos w hw).1) (fun w hw => (hpos w hw).2) ht ht')
  have et : 0+xLen pre+t*d.dx=X := by rw [hx1]; dsimp [t,d,joinLeg]; ring
  rw [et,hp1] at hs
  unfold layoutG layoutH; rw [he]; simpa [pre,d,joinLeg,List.append_assoc] using hs

/-- In either scanning direction, distance of the center phase from an endpoint
is exactly the distance to the corresponding point on the physical core. -/
theorem core_margin {P b X : ℝ} (i : ℕ)
    (hlo : b ≤ startP P i + turnSign i*(X-startX P i))
    (hhi : startP P i + turnSign i*(X-startX P i) ≤ P-b) :
    startX P i+b ≤ X ∧ X ≤ startX P i+P-b := by
  rcases turnSign_cases i with h | h <;> simp only [startP,h] at hlo hhi <;>
    constructor <;> linarith

/-- A quantitative safe-unloading test. No compact-set or small-angle
claim is assumed here: the two displayed bounds imply all four coordinates
are on one and the same actual closed core segment. -/
theorem core_unload_margin {η P b : ℝ} (C : ℕ → ℝ) {m i : ℕ} (hi : i≤m)
    (hη : 0 < η) (hP : 0 < P) (hg : ∀ j<m, C j+η*P < C (j+1)) (X Y v : ℝ)
    (hb : 0≤b) (hx : startX P i+b ≤ X) (hx' : X≤startX P i+P-b)
    (hy : |Y|+|v| ≤ η*b) (hv : |((turnSign i-1)/η)*v| ≤ b) :
    let g := (layoutG η P C m).run
    let h := (layoutH η P C m).run
    unloader g h ((loader g h (X,Y)).1+v,(loader g h (X,Y)).2) =
      (X-((turnSign i-1)/η)*v,Y+turnSign i*v) := by
  have hx0 : startX P i ≤ X := by linarith
  have hx1 : X ≤ startX P i+P := by linarith
  have hc := layoutG_core C hi hη hP hg X hx0 hx1
  have hY := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg v)).trans hy)
  have hyv := abs_le.mp ((abs_add_le Y v).trans hy)
  have he0 := mul_nonneg hη.le (show 0≤X-startX P i-b by linarith)
  have he1 := mul_nonneg hη.le (show 0≤startX P i+P-b-X by linarith)
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  apply core_unload_horizontal C hi hη hP hg
  · exact ⟨hx0,hx1⟩
  · constructor <;> linarith
  · rw [hc]; constructor <;> nlinarith [hY.1,hY.2]
  · rw [hc]; constructor <;> nlinarith [hyv.1,hyv.2]

end CW2
