import CW2.LayoutDetour
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace CW2

/-- The first column of the honest affine chart is fixed by the prescribed
central row, regardless of how its transverse column was produced. -/
theorem row_patch_columns {α η P : ℝ} {C : ℕ→ℝ} {m i : ℕ}
    (S : RowLoader α η P C m) (hP : 0<P) (hi : i≤m)
    (p : AffinePatch S.tail.net.F (Set.Ioo (startX P i) (startX P i+P))) :
    p.A.a=η ∧ p.A.c=turnSign i := by
  let x1 := startX P i+P/3
  let x2 := startX P i+2*P/3
  have h1 : x1∈Set.Ioo (startX P i) (startX P i+P) := by
    constructor <;> dsimp [x1] <;> linarith
  have h2 : x2∈Set.Ioo (startX P i) (startX P i+P) := by
    constructor <;> dsimp [x2] <;> linarith
  have e1 := p.chart (p.contains x1 h1)
  have e2 := p.chart (p.contains x2 h2)
  rw [S.core hi x1 ⟨h1.1.le,h1.2.le⟩] at e1
  rw [S.core hi x2 ⟨h2.1.le,h2.2.le⟩] at e2
  have hq1 := congrArg Prod.fst e1
  have hq2 := congrArg Prod.fst e2
  have hp1 := congrArg Prod.snd e1
  have hp2 := congrArg Prod.snd e2
  simp only [rowCenter,Affine.run,Prod.fst,Prod.snd,mul_zero,add_zero] at hq1 hq2 hp1 hp2
  have he : x2-x1=P/3 := by dsimp [x1,x2]; ring
  constructor
  · have h : (p.A.a-η)*(P/3)=0 := by
      rw [←he]
      linear_combination (hq1-hq2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  · have h : (p.A.c-turnSign i)*(P/3)=0 := by
      rw [←he]
      linear_combination (hp1-hp2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))

/-- A compact inner interval has a uniform open strip in a proved chart. -/
theorem AffinePatch.strip {F : Point→Point} {J : Set ℝ} (p : AffinePatch F J)
    (l u : ℝ) (h : Set.Icc l u⊆J) :
    ∃ r : ℝ, 0<r ∧ ∀ X∈Set.Icc l u, ∀ d Y : ℝ,
      |d|<r → |Y|<r → (X+d,Y)∈p.O := by
  let K : Set Point := Set.Icc l u ×ˢ ({0} : Set ℝ)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hsub : K⊆p.O := by
    intro z hz
    have hz2 : z.2=0 := Set.mem_singleton_iff.mp hz.2
    have hz1 := p.contains z.1 (h hz.1)
    rwa [show (z.1,(0:ℝ))=z by exact Prod.ext rfl hz2.symm] at hz1
  obtain ⟨r,hr,hthick⟩ := hK.exists_thickening_subset_open p.openO hsub
  refine ⟨r,hr,?_⟩
  intro X hX d Y hd hY
  apply hthick
  rw [Metric.mem_thickening_iff]
  refine ⟨(X,0),⟨hX,by simp⟩,?_⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp only [add_sub_cancel_left,sub_zero]
  exact max_lt hd hY

/-- On core interior, a horizontal deposit is converted back into the
correct vertical signed increment, without assuming a particular chart.
Only determinant -1 and the prescribed first column are used. -/
theorem row_unload_chart {α η P : ℝ} {C : ℕ→ℝ} {m i : ℕ}
    (S : RowLoader α η P C m) (hP : 0<P) (hi : i≤m) {b : ℝ} (hb : 0<b) :
    ∃ r M : ℝ, 0<r ∧ 0≤M ∧
      ∀ X∈Set.Icc (startX P i+b) (startX P i+P-b), ∀ Y v : ℝ,
        |Y|+(M+1)*|v|<r →
        ∃ X' : ℝ, |X'-X|≤M*|v| ∧
          S.tail.net.I ((S.tail.net.F (X,Y)).1+v,(S.tail.net.F (X,Y)).2) =
            (X',Y+turnSign i*v) := by
  obtain ⟨p⟩ := S.patch hi
  obtain ⟨h1,h2⟩ := row_patch_columns S hP hi p
  have hd := p.area
  change p.A.a*p.A.d-p.A.b*p.A.c= -1 at hd
  rw [h1,h2] at hd
  obtain ⟨r,hr,hstrip⟩ := p.strip (startX P i+b) (startX P i+P-b) (by
    intro x hx; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  let M := |p.A.d|
  have hM : 0≤M := abs_nonneg _
  refine ⟨r,M,hr,hM,?_⟩
  intro X hx Y v hsmall
  let X' := X-p.A.d*v
  have hs : |turnSign i|=1 := by rcases turnSign_cases i with h|h <;> simp [h]
  have hvx : |-(p.A.d*v)|=M*|v| := by rw [abs_neg,abs_mul] <;> rfl
  have hvy : |Y+turnSign i*v|≤|Y|+|v| := by
    have h := abs_add_le Y (turnSign i*v)
    rwa [abs_mul,hs,one_mul] at h
  have hsmallY : |Y|<r := by nlinarith [mul_nonneg (show 0≤M+1 by linarith) (abs_nonneg v)]
  have hsmallV : M*|v|<r := by nlinarith [abs_nonneg Y,abs_nonneg v]
  have hsmallY' : |Y+turnSign i*v|<r := hvy.trans_lt (by nlinarith [mul_nonneg hM (abs_nonneg v)])
  have hO1 : (X,Y)∈p.O := by simpa using hstrip X hx 0 Y (by simpa using hr) hsmallY
  have hO2 : (X',Y+turnSign i*v)∈p.O := by
    have hh := hstrip X hx (-(p.A.d*v)) (Y+turnSign i*v) (by rw [hvx]; exact hsmallV) hsmallY'
    simpa [X',sub_eq_add_neg] using hh
  have hmap : S.tail.net.F (X',Y+turnSign i*v) =
      ((S.tail.net.F (X,Y)).1+v,(S.tail.net.F (X,Y)).2) := by
    rw [p.chart hO1,p.chart hO2]
    apply Prod.ext <;> dsimp [Affine.run,X']
    · rw [h1]; linear_combination -v*hd
    · rw [h2]; ring
  refine ⟨X',?_,?_⟩
  · change |X-p.A.d*v-X|≤M*|v|
    rw [show X-p.A.d*v-X= -(p.A.d*v) by ring,hvx]
  · rw [←hmap,S.tail.net.left]

/-- Finite common strip and displacement bounds across all row charts. -/
theorem detour_unload_ready {α η P : ℝ} {C : ℕ→ℝ} {m : ℕ}
    (S : RowLoader α η P C m) (hP : 0<P) {b : ℝ} (hb : 0<b) :
    ∃ r M : ℝ, 0<r ∧ 0≤M ∧
      ∀ i≤m, ∀ X∈Set.Icc (startX P i+b) (startX P i+P-b), ∀ Y v : ℝ,
        |Y|+(M+1)*|v|<r →
        ∃ X' : ℝ, |X'-X|≤M*|v| ∧
          S.tail.net.I ((S.tail.net.F (X,Y)).1+v,(S.tail.net.F (X,Y)).2) =
            (X',Y+turnSign i*v) := by
  have aux (n : ℕ) (hn : n≤m+1) :
      ∃ r M : ℝ, 0<r ∧ 0≤M ∧
        ∀ i<n, ∀ X∈Set.Icc (startX P i+b) (startX P i+P-b), ∀ Y v : ℝ,
          |Y|+(M+1)*|v|<r →
          ∃ X' : ℝ, |X'-X|≤M*|v| ∧
            S.tail.net.I ((S.tail.net.F (X,Y)).1+v,(S.tail.net.F (X,Y)).2) =
              (X',Y+turnSign i*v) := by
    induction n with
    | zero => exact ⟨1,0,zero_lt_one,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨r,M,hr,hM,hprev⟩ := ih (by omega)
      obtain ⟨s,N,hs,hN,hnext⟩ := row_unload_chart S hP (show n≤m by omega) hb
      let r' := min r s
      let M' := max M N
      refine ⟨r',M',lt_min hr hs,hM.trans (le_max_left _ _),?_⟩
      intro i hi X hx Y v hv
      by_cases h : i=n
      · subst i
        have he : |Y|+(N+1)*|v|<s := by
          have hh := mul_le_mul_of_nonneg_right (add_le_add_right (le_max_right M N) 1) (abs_nonneg v)
          have hrad : r'≤s := min_le_right _ _
          linarith
        obtain ⟨X',hd,heq⟩ := hnext X hx Y v he
        exact ⟨X',hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg v)),heq⟩
      · have he : |Y|+(M+1)*|v|<r := by
          have hh := mul_le_mul_of_nonneg_right (add_le_add_right (le_max_left M N) 1) (abs_nonneg v)
          have hrad : r'≤r := min_le_left _ _
          linarith
        obtain ⟨X',hd,heq⟩ := hprev i (by omega) X hx Y v he
        exact ⟨X',hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg v)),heq⟩
  obtain ⟨r,M,hr,hM,h⟩ := aux (m+1) le_rfl
  exact ⟨r,M,hr,hM,fun i hi => h i (by omega)⟩

end CW2
