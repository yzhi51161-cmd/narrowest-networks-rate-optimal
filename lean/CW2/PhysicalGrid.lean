import CW2.RecordedRows
import CW2.MatchedGrid

noncomputable section
namespace CW2.Matched

/-- The physical partition: one core and two half-joins per row, followed
by the final core. The final vertex is startX P m + P. -/
def bendVertex (P : ℝ) (j : ℕ) : ℝ :=
  if j%3=0 then startX P (j/3)
  else if j%3=1 then startX P (j/3)+P
  else startX P (j/3)+P+1/2

@[simp] theorem bendVertex_three (P : ℝ) (i : ℕ) :
    bendVertex P (3*i)=startX P i := by
  have hd : (3*i)/3=i := by omega
  have hm : (3*i)%3=0 := by omega
  simp [bendVertex,hd,hm]

@[simp] theorem bendVertex_three_one (P : ℝ) (i : ℕ) :
    bendVertex P (3*i+1)=startX P i+P := by
  have hd : (3*i+1)/3=i := by omega
  have hm : (3*i+1)%3=1 := by omega
  simp [bendVertex,hd,hm]

@[simp] theorem bendVertex_three_two (P : ℝ) (i : ℕ) :
    bendVertex P (3*i+2)=startX P i+P+1/2 := by
  have hd : (3*i+2)/3=i := by omega
  have hm : (3*i+2)%3=2 := by omega
  simp [bendVertex,hd,hm]

theorem bendVertex_step {P : ℝ} (hP : 0<P) (j : ℕ) :
    bendVertex P j<bendVertex P (j+1) := by
  let i := j/3
  have hj : j=3*i ∨ j=3*i+1 ∨ j=3*i+2 := by dsimp [i]; omega
  rcases hj with h|h|h
  · rw [h,bendVertex_three,bendVertex_three_one]; linarith
  · rw [h,bendVertex_three_one,show 3*i+1+1=3*i+2 by omega,bendVertex_three_two]; linarith
  · rw [h,bendVertex_three_two,show 3*i+2+1=3*(i+1) by omega,bendVertex_three,startX_succ]
    linarith

def physicalGrid (P : ℝ) (hP : 0<P) (m : ℕ) : Grid (3*m) where
  v := bendVertex P
  zero := by simpa using (bendVertex_three P 0).trans (by simp [startX])
  step i _ := bendVertex_step hP i

@[simp] theorem physicalGrid_end (P : ℝ) (hP : 0<P) (m : ℕ) :
    (physicalGrid P hP m).v (3*m+1)=startX P m+P := bendVertex_three_one P m

theorem bendTimes_length (P : ℝ) (m : ℕ) : (bendTimes P m).length=3*m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bendTimes,ih] <;> omega

theorem bendTimes_get (P : ℝ) (m k : ℕ) (hk : k<(bendTimes P m).length) :
    (bendTimes P m)[k]=bendVertex P (k+1) := by
  induction m with
  | zero => simp [bendTimes] at hk
  | succ m ih =>
    change (bendTimes P m ++ [startX P m+P,startX P m+P+1/2,startX P (m+1)])[k]'(by exact hk)=_
    by_cases h : k<(bendTimes P m).length
    · rw [List.getElem_append_left h]
      exact ih h
    · simp only [bendTimes_length] at h hk
      have hk' : k≥(bendTimes P m).length := by rw [bendTimes_length]; omega
      rw [List.getElem_append_right hk']
      simp only [bendTimes_length]
      have hk'' : k=3*m ∨ k=3*m+1 ∨ k=3*m+2 := by omega
      rcases hk'' with h|h|h
      · subst k; simp
      · subst k
        simp [show 3*m+1-3*m=1 by omega,show 3*m+1+1=3*m+2 by omega]
      · subst k
        simp [show 3*m+2-3*m=2 by omega,show 3*m+2+1=3*(m+1) by omega]

theorem Recorded.length_of_times {α η P : ℝ} {C : ℕ→ℝ} {m : ℕ}
    {S : RowLoader α η P C m} (R : Recorded S.tail)
    (htimes : R.steps.map Bend.time=bendTimes P m) : R.steps.length=3*m := by
  simpa [bendTimes_length] using congrArg List.length htimes

theorem Recorded.cut_of_times {α η P : ℝ} {C : ℕ→ℝ} {m : ℕ}
    {S : RowLoader α η P C m} (R : Recorded S.tail)
    (htimes : R.steps.map Bend.time=bendTimes P m) (k : ℕ) (hk : k<R.steps.length) :
    R.steps[k].time=bendVertex P (k+1) := by
  have hh : k<(bendTimes P m).length := by rw [←htimes,List.length_map]; exact hk
  rw [←bendTimes_get P m k hh]
  have hmap : (R.steps.map Bend.time)[k]'(by simpa using hk)=R.steps[k].time := by simp
  exact hmap.symm.trans (List.getElem_of_eq htimes (by simpa using hk))

theorem physicalGrid_affine {P : ℝ} (hP : 0<P) (m : ℕ) (G : ℝ→ℝ)
    (hrow : ∀ i ≤ m, ∃ s b : ℝ, ∀ X∈Set.Icc (startX P i) (startX P i+P), G X=s*X+b)
    (hgap : ∀ i < m, ∃ s b : ℝ, ∀ X∈Set.Icc (startX P i+P) (startX P (i+1)), G X=s*X+b) :
    ∀ j ≤ 3*m, ∃ s b : ℝ, ∀ X∈Set.Icc ((physicalGrid P hP m).v j)
      ((physicalGrid P hP m).v (j+1)), G X=s*X+b := by
  intro j hj
  let i := j/3
  have hcases : j=3*i ∨ j=3*i+1 ∨ j=3*i+2 := by dsimp [i]; omega
  change ∃ s b : ℝ, ∀ X∈Set.Icc (bendVertex P j) (bendVertex P (j+1)), _
  rcases hcases with h|h|h
  · rw [h,bendVertex_three,bendVertex_three_one]
    exact hrow i (by omega)
  · rw [h,bendVertex_three_one,show 3*i+1+1=3*i+2 by omega,bendVertex_three_two]
    obtain ⟨s,b,hs⟩ := hgap i (by omega)
    refine ⟨s,b,fun X hx => hs X ⟨hx.1,?_⟩⟩
    rw [startX_succ]; linarith [hx.2]
  · rw [h,bendVertex_three_two,show 3*i+2+1=3*(i+1) by omega,bendVertex_three]
    obtain ⟨s,b,hs⟩ := hgap i (by omega)
    exact ⟨s,b,fun X hx => hs X ⟨by linarith [hx.1],hx.2⟩⟩

end CW2.Matched
