import CW2.TailState

noncomputable section
namespace CW2

def mirror (z : Point) : Point := (z.1,-z.2)
def mirrorAffine : Affine := ⟨1,0,0,-1,0,0⟩

@[simp] theorem mirror_eval (z : Point) : mirrorAffine.run z=mirror z := by
  simp [mirrorAffine,Affine.run,mirror]

@[simp] theorem mirror_mirror (z : Point) : mirror (mirror z)=z := by
  simp [mirror]

@[simp] theorem mirror_zero (X : ℝ) : mirror (X,0)=(X,0) := by simp [mirror]

theorem mirror_continuous : Continuous mirror := by
  unfold mirror
  fun_prop

theorem mirror_ray (c v : Point) (t X : ℝ) :
    mirror (rayAt c v t X)=rayAt (mirror c) (mirror v) t X := by
  apply Prod.ext <;> dsimp [mirror,rayAt,pAdd,pScale] <;> ring

theorem mirror_det : mirrorAffine.det = -1 := by norm_num [mirrorAffine,Affine.det]

def AffinePatch.mirror {F : Point→Point} {J : Set ℝ} (p : AffinePatch F J) :
    AffinePatch (CW2.mirror ∘ (F ∘ CW2.mirror)) J where
  A := mirrorAffine.after (p.A.after mirrorAffine)
  O := CW2.mirror ⁻¹' p.O
  openO := p.openO.preimage mirror_continuous
  contains t ht := by
    change CW2.mirror (t,0)∈p.O
    rw [mirror_zero]; exact p.contains t ht
  chart z hz := by
    change CW2.mirror (F (CW2.mirror z))=_
    rw [Affine.run_after,Affine.run_after,mirror_eval,p.chart hz,mirror_eval]
  area := by rw [Affine.det_after,Affine.det_after,mirror_det,p.area]; norm_num

def Reversible.mirror {α : ℝ} (R : Reversible α) : Reversible α where
  F := CW2.mirror ∘ (R.F ∘ CW2.mirror)
  I := CW2.mirror ∘ (R.I ∘ CW2.mirror)
  cost := R.cost
  contF := mirror_continuous.comp (R.contF.comp mirror_continuous)
  contI := mirror_continuous.comp (R.contI.comp mirror_continuous)
  left z := by simp [Function.comp_apply,R.left]
  right z := by simp [Function.comp_apply,R.right]
  compF := by
    have h := compiles_seq (compiles_seq (compiles_affine α mirrorAffine) R.compF)
      (compiles_affine α mirrorAffine)
    have he : mirrorAffine.run=CW2.mirror := funext mirror_eval
    rw [he] at h
    simpa using h
  compI := by
    have h := compiles_seq (compiles_seq (compiles_affine α mirrorAffine) R.compI)
      (compiles_affine α mirrorAffine)
    have he : mirrorAffine.run=CW2.mirror := funext mirror_eval
    rw [he] at h
    simpa using h

def TailState.mirror {α t : ℝ} {c v : Point} (S : TailState α t c v) :
    TailState α t (CW2.mirror c) (CW2.mirror v) where
  net := S.net.mirror
  tail X hX := by
    change CW2.mirror (S.net.F (CW2.mirror (X,0)))=_
    rw [mirror_zero,S.tail X hX,mirror_ray]
  patch := S.patch.mirror

theorem TailState.mirror_eval {α t : ℝ} {c v : Point} (S : TailState α t c v) (X : ℝ) :
    S.mirror.net.F (X,0)=CW2.mirror (S.net.F (X,0)) := by
  change CW2.mirror (S.net.F (CW2.mirror (X,0)))=_
  rw [mirror_zero]

@[simp] theorem TailState.mirror_cost {α t : ℝ} {c v : Point} (S : TailState α t c v) :
    S.mirror.net.cost=S.net.cost := rfl

end CW2
