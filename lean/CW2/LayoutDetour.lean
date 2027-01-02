import CW2.DetourSymmetric
import CW2.Layout

noncomputable section
namespace CW2

def rowCenter (η P : ℝ) (C : ℕ→ℝ) (i : ℕ) (X : ℝ) : Point :=
  (C i+η*(X-startX P i),startP P i+turnSign i*(X-startX P i))

theorem startX_mono_detour {P : ℝ} (hP : 0≤P) {i j : ℕ} (h : i≤j) :
    startX P i≤startX P j := by
  unfold startX; gcongr <;> exact_mod_cast h

theorem startX_separate {P : ℝ} (hP : 0≤P) {i j : ℕ} (h : i<j) :
    startX P i+P≤startX P j := by
  have h1 := startX_mono_detour hP (show i+1≤j by omega)
  rw [startX_succ] at h1; linarith

theorem startX_nonnegative {P : ℝ} (hP : 0≤P) (i : ℕ) : 0≤startX P i := by
  unfold startX; positivity

structure RowLoader (α η P : ℝ) (C : ℕ→ℝ) (m : ℕ) where
  tail : TailState α (startX P m) (C m,startP P m) (η,turnSign m)
  cost : tail.net.cost=3*m
  upper : ∀ X∈Set.Icc 0 (startX P m), (tail.net.F (X,0)).1≤C m
  oldCore : ∀ i<m, ∀ X∈Set.Icc (startX P i) (startX P i+P),
    tail.net.F (X,0)=rowCenter η P C i X
  oldPatch : ∀ i<m,
    Nonempty (AffinePatch tail.net.F (Set.Ioo (startX P i) (startX P i+P)))
  oldGap : ∀ i<m, ∀ X∈Set.Icc (startX P i+P) (startX P (i+1)),
    (tail.net.F (X,0)).2≤0 ∨ P≤(tail.net.F (X,0)).2

theorem RowLoader.core {α η P : ℝ} {C : ℕ→ℝ} {m : ℕ} (S : RowLoader α η P C m)
    {i : ℕ} (hi : i≤m) (X : ℝ) (hx : X∈Set.Icc (startX P i) (startX P i+P)) :
    S.tail.net.F (X,0)=rowCenter η P C i X := by
  by_cases he : i=m
  · subst i; simpa [rowCenter,rayAt,pAdd,pScale,mul_comm] using S.tail.tail X hx.1
  · exact S.oldCore i (by omega) X hx

theorem RowLoader.patch {α η P : ℝ} {C : ℕ→ℝ} {m : ℕ} (S : RowLoader α η P C m)
    {i : ℕ} (hi : i≤m) :
    Nonempty (AffinePatch S.tail.net.F (Set.Ioo (startX P i) (startX P i+P))) := by
  by_cases he : i=m
  · subst i; exact ⟨S.tail.patch.restrict (fun x hx => hx.1)⟩
  · exact S.oldPatch i (by omega)

def initialRow (α η P : ℝ) (C : ℕ→ℝ) : RowLoader α η P C 0 where
  tail := (startTail α η (C 0)).relabel
    (by simp [startX]) (by simp [startP,turnSign]) (by simp [turnSign])
  cost := by simp [startTail]
  upper X hx := by
    have hh : X∈Set.Icc (0:ℝ) 0 := by simpa [startX] using hx
    have hx0 : X=0 := by linarith [hh.1,hh.2]
    subst X; simp [startTail,startAffine,Affine.run]
  oldCore := by simp
  oldPatch := by simp
  oldGap := by simp

/-- Construct one actual network for each finite table of increasing codes.
No regularity of the code gaps is required. -/
theorem rowLoader_exists {α η P : ℝ} (ha : 0<α) (hb : α<1)
    (hη : 0<η) (hP : 0<P) (C : ℕ→ℝ) (m : ℕ)
    (hg : ∀ i<m, C i+η*P<C (i+1)) :
    Nonempty (RowLoader α η P C m) := by
  induction m with
  | zero => exact ⟨initialRow α η P C⟩
  | succ m ih =>
    obtain ⟨S⟩ := ih (fun i hi => hg i (by omega))
    let t := startX P m
    let c : Point := (C m,startP P m)
    let s := turnSign m
    let G := C (m+1)-(C m+η*P)
    let a := rayAt c (η,s) t (t+P)
    have hG : 0<G := sub_pos.mpr (hg m (by omega))
    have ht : 0≤t := startX_nonnegative hP.le m
    have hs : s=1 ∨ s= -1 := turnSign_cases m
    have ha1 : a.1=C m+η*P := by dsimp [a,c,t,s,rayAt,pAdd,pScale]; ring
    have ha2 : a.2=startP P (m+1) := by
      dsimp [a,c,t,s,rayAt,pAdd,pScale]; rw [startP_step]; ring
    obtain ⟨U,hcost,hpast,hgap,hpatch⟩ := append_detour ha hb hη hG hP ht hs c S.tail S.upper
    have htime : t+P+1=startX P (m+1) := (startX_succ P m).symm
    have hcenter : pAdd a (G,0)=(C (m+1),startP P (m+1)) := by
      apply Prod.ext <;> dsimp only [pAdd,Prod.fst,Prod.snd]
      · rw [ha1]; dsimp [G]; ring
      · rw [add_zero,ha2]
    have hv : (η,-s)=(η,turnSign (m+1)) := by rw [turnSign_succ]
    let T := U.relabel htime hcenter hv
    have hT (X : ℝ) : T.net.F (X,0)=U.net.F (X,0) := by simp [T]
    let hcold (X : ℝ) (hx : X∈Set.Icc 0 (t+P)) := hpast X hx
    refine ⟨⟨T,?_,?_,?_,?_,?_⟩⟩
    · simp [T,hcost,S.cost] <;> omega
    · intro X hx
      rw [hT]
      by_cases hh : X≤t+P
      · rw [hpast X ⟨hx.1,hh⟩]
        by_cases hxt : X≤t
        · have h := S.upper X ⟨hx.1,hxt⟩
          dsimp [G] at hG
          nlinarith [mul_nonneg hη.le hP.le]
        · have he := S.tail.tail X (le_of_not_ge hxt)
          rw [he]
          dsimp [rayAt,pAdd,pScale,c,t]
          have hm := mul_le_mul_of_nonneg_left (show X-startX P m≤P by linarith) hη.le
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
      · have hi' : i<m := by omega
        have he := startX_separate hP.le hi'
        have hxb : X≤t+P := by dsimp [t]; linarith [hx.2.trans he]
        rw [hpast X ⟨(startX_nonnegative hP.le i).trans hx.1,hxb⟩]
        exact S.oldCore i hi' X hx
    · intro i hi
      have hi' : i≤m := by omega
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
      · have hi' : i<m := by omega
        have he := startX_mono_detour hP.le (show i+1≤m by omega)
        have hxb : X≤t+P := by dsimp [t]; linarith [hx.2.trans he]
        rw [hpast X ⟨by linarith [startX_nonnegative hP.le i,hx.1],hxb⟩]
        exact S.oldGap i hi' X hx

end CW2
