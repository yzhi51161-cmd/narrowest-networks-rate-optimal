import CW2.RecordedSymmetric
import CW2.LayoutDetour

noncomputable section
namespace CW2.Matched

def bendTimes (P : ℝ) : ℕ→List ℝ
  | 0 => []
  | m+1 => bendTimes P m++[startX P m+P,startX P m+P+1/2,startX P (m+1)]

/-- Construct one actual network for each finite table of increasing codes.
No regularity of the code gaps is required. -/
theorem recorded_rowLoader_exists {α η P : ℝ} (ha : 0 <α) (hb : α <1)
    (hη : 0 <η) (hP : 0 <P) (C : ℕ→ℝ) (m : ℕ)
    (hg : ∀ i <m, C i+η*P <C (i+1)) :
    ∃ S : RowLoader α η P C m, ∃ R : Recorded S.tail, R.steps.map Bend.time=bendTimes P m := by
  induction m with
  | zero =>
    let R : Recorded (initialRow α η P C).tail := (initialRecorded α η (C 0)).relabel
      (by simp [startX]) (by simp [startP,turnSign]) (by simp [turnSign])
    exact ⟨initialRow α η P C,R,by simp [R,Recorded.relabel_times,initialRecorded,bendTimes]⟩
  | succ m ih =>
    obtain ⟨S,RS,hTimes⟩ := ih (fun i hi => hg i (by omega))
    let t := startX P m
    let c : Point := (C m,startP P m)
    let s := turnSign m
    let G := C (m+1)-(C m+η*P)
    let a := rayAt c (η,s) t (t+P)
    have hG : 0 <G := sub_pos.mpr (hg m (by omega))
    have ht : 0≤ t := startX_nonnegative hP.le m
    have hs : s=1 ∨ s= -1 := turnSign_cases m
    have ha1 : a.1=C m+η*P := by dsimp [a,c,t,s,rayAt,pAdd,pScale]; ring
    have ha2 : a.2=startP P (m+1) := by
      dsimp [a,c,t,s,rayAt,pAdd,pScale]; rw [startP_step]; ring
    obtain ⟨U,RU,hTimesU,hcost,hpast,hgap,hpatch⟩ := append_recorded ha hb hη hG hP ht hs c S.tail RS S.upper
    have htime : t+P+1=startX P (m+1) := (startX_succ P m).symm
    have hcenter : pAdd a (G,0)=(C (m+1),startP P (m+1)) := by
      apply Prod.ext <;> dsimp only [pAdd,Prod.fst,Prod.snd]
      · rw [ha1]; dsimp [G]; ring
      · rw [add_zero,ha2]
    have hv : (η,-s)=(η,turnSign (m+1)) := by rw [turnSign_succ]
    let T := U.relabel htime hcenter hv
    have hT (X : ℝ) : T.net.F (X,0)=U.net.F (X,0) := by simp [T]
    let hcold (X : ℝ) (hx : X∈Set.Icc 0 (t+P)) := hpast X hx
    let RT : Recorded T := RU.relabel htime hcenter hv
    refine ⟨⟨T,?_,?_,?_,?_,?_⟩,RT,?_⟩
    · simp [T,hcost,S.cost] <;> omega
    · intro X hx
      rw [hT]
      by_cases hh : X≤ t+P
      · rw [hpast X ⟨hx.1,hh⟩]
        by_cases hxt : X≤ t
        · have h := S.upper X ⟨hx.1,hxt⟩
          dsimp [G] at hG
          nlinarith [mul_nonneg hη.le hP.le]
        · have he := S.tail.tail X (le_of_not_ge hxt)
          rw [he]
          dsimp [rayAt,pAdd,pScale,c,t]
          have hm := mul_le_mul_of_nonneg_left (show X-startX P m≤ P by linarith) hη.le
          dsimp [G] at hG
          linarith
      · have hx' : X∈Set.Icc (t+P) (t+P+1) := ⟨le_of_not_ge hh,htime.symm ▸ hx.2⟩
        have he := (hgap X hx').2
        rw [ha1] at he; dsimp [G] at he; linarith
    · intro i hi X hx
      rw [hT]
      by_cases e : i=m
      · subst i
        rw [hpast X ⟨(startX_nonnegative hP.le m).trans hx.1,hx.2⟩]
        exact S.core le_rfl X hx
      · have hi' : i <m := by omega
        have he := startX_separate hP.le hi'
        have hxb : X≤ t+P := by dsimp [t]; linarith [hx.2.trans he]
        rw [hpast X ⟨(startX_nonnegative hP.le i).trans hx.1,hxb⟩]
        exact S.oldCore i hi' X hx
    · intro i hi
      have hi' : i≤ m := by omega
      have hsub : Set.Ioo (startX P i) (startX P i+P) ⊆ Set.Ico 0 (t+P) := by
        intro X hx
        have he := startX_mono_detour hP.le hi'
        exact ⟨(startX_nonnegative hP.le i).trans hx.1.le,
          hx.2.trans_le (by dsimp [t]; linarith)⟩
      have h := hpatch _ hsub (S.patch hi')
      simpa [T] using h
    · intro i hi X hx
      rw [hT]
      by_cases e : i=m
      · subst i
        have hx' : X∈Set.Icc (t+P) (t+P+1) := ⟨hx.1,htime.symm ▸ hx.2⟩
        have hh := (hgap X hx').1
        rw [ha2] at hh
        rcases hs with h|h
        · have he : startP P (m+1)=P := by rw [startP_step,startP]; dsimp [s] at h; rw [h]; ring
          rw [he] at hh
          have hmul := congrArg (fun v : ℝ => v*((U.net.F (X,0)).2-P)) h
          right; linarith only [hh,hmul]
        · have he : startP P (m+1)=0 := by rw [startP_step,startP]; dsimp [s] at h; rw [h]; ring
          rw [he] at hh
          have hmul := congrArg (fun v : ℝ => v*((U.net.F (X,0)).2-0)) h
          left; linarith only [hh,hmul]
      · have hi' : i <m := by omega
        have he := startX_mono_detour hP.le (show i+1≤ m by omega)
        have hxb : X≤ t+P := by dsimp [t]; linarith [hx.2.trans he]
        rw [hpast X ⟨by linarith [startX_nonnegative hP.le i,hx.1],hxb⟩]
        exact S.oldGap i hi' X hx

    · dsimp only [RT]
      rw [Recorded.relabel_times,hTimesU,hTimes,bendTimes]
      dsimp [t]
      rw [←startX_succ P m]

end CW2.Matched
