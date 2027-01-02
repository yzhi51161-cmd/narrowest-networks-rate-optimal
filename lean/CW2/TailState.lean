import CW2.CornerPatch

noncomputable section
namespace CW2

def rayAt (c v : Point) (t X : ℝ) : Point :=
  pAdd c (pScale (X-t) v)

@[simp] theorem rayAt_start (c v : Point) (t : ℝ) : rayAt c v t t=c := by
  simp [rayAt,pAdd,pScale]

theorem rayAt_rebase (c v : Point) (t T X : ℝ) :
    rayAt c v t X=rayAt (rayAt c v t T) v T X := by
  apply Prod.ext <;> dsimp [rayAt,pAdd,pScale] <;> ring

theorem rayAt_sub (c v : Point) (t X : ℝ) :
    pSub (rayAt c v t X) c=pScale (X-t) v :=
  pSub_add_left _ _

/-- After the completed part of the polygonal path, the actual reversible
network has one affine tail on the horizontal input ray. -/
structure TailState (α t : ℝ) (c v : Point) where
  net : Reversible α
  tail : ∀ X≥t, net.F (X,0)=rayAt c v t X
  patch : AffinePatch net.F (Set.Ioi t)

def TailState.bend {α t : ℝ} {c v : Point} (S : TailState α t c v)
    (ha : 0<α) (hb : α<1) (T : ℝ) (hT : t≤T) (w : Point) (hv : det2 v w≠0) :
    TailState α T (rayAt c v t T) w where
  net := (Reversible.bend ha hb (rayAt c v t T) hv).after S.net
  tail X hX := by
    change corner α (rayAt c v t T) v w (S.net.F (X,0))=_
    rw [S.tail X (hT.trans hX),rayAt_rebase c v t T X]
    exact corner_ray ha hb _ hv (sub_nonneg.mpr hX)
  patch := by
    let p := S.patch.restrict (J':=Set.Ioi T) (fun X hX => lt_of_le_of_lt hT hX)
    exact p.advance ha hb S.net.contF (rayAt c v t T) hv (by
      intro X hX
      have hx : T<X := hX
      rw [S.tail X (hT.trans hx.le),rayAt_rebase c v t T X]
      change 0<normal α v w (pSub (rayAt (rayAt c v t T) v T X) (rayAt c v t T)) ∧
        0<normal (1/α) v w (pSub (rayAt (rayAt c v t T) v T X) (rayAt c v t T))
      rw [rayAt_sub,normal_scale,normal_scale,normal_v _ hv,normal_v _ hv,mul_one]
      exact ⟨sub_pos.mpr hx,sub_pos.mpr hx⟩)

theorem TailState.bend_eval {α t : ℝ} {c v : Point} (S : TailState α t c v)
    (ha : 0<α) (hb : α<1) (T : ℝ) (hT : t≤T) (w : Point) (hv : det2 v w≠0)
    (z : Point) :
    (S.bend ha hb T hT w hv).net.F z=corner α (rayAt c v t T) v w (S.net.F z) := rfl

@[simp] theorem TailState.bend_cost {α t : ℝ} {c v : Point} (S : TailState α t c v)
    (ha : 0<α) (hb : α<1) (T : ℝ) (hT : t≤T) (w : Point) (hv : det2 v w≠0) :
    (S.bend ha hb T hT w hv).net.cost=S.net.cost+1 := rfl

theorem TailState.bend_past {α t : ℝ} {c v : Point} (S : TailState α t c v)
    (ha : 0<α) (hb : α<1) (T : ℝ) (hT : t≤T) (w : Point) (hv : det2 v w≠0)
    (hs : ∀ X∈Set.Ico 0 T, S.net.F (X,0)∈pastZone α (rayAt c v t T) v w) :
    ∀ X∈Set.Icc 0 T, (S.bend ha hb T hT w hv).net.F (X,0)=S.net.F (X,0) := by
  intro X hX
  rcases lt_or_eq_of_le hX.2 with hh|hh
  · have h := hs X ⟨hX.1,hh⟩
    change normal α v w (pSub (S.net.F (X,0)) (rayAt c v t T))<0 ∧
      normal (1/α) v w (pSub (S.net.F (X,0)) (rayAt c v t T))<0 at h
    rw [TailState.bend_eval,corner_past ha hb _ hv _ h.1.le h.2.le]
  · subst X; rw [(S.bend ha hb T hT w hv).tail T le_rfl,rayAt_start,S.tail T hT]

def TailState.bend_preserves {α t : ℝ} {c v : Point} (S : TailState α t c v)
    (ha : 0<α) (hb : α<1) (T : ℝ) (hT : t≤T) (w : Point) (hv : det2 v w≠0)
    (hs : ∀ X∈Set.Ico 0 T, S.net.F (X,0)∈pastZone α (rayAt c v t T) v w)
    {J : Set ℝ} (p : AffinePatch S.net.F J) (hJ : J⊆Set.Ico 0 T) :
    AffinePatch (S.bend ha hb T hT w hv).net.F J :=
  p.preserve ha hb S.net.contF _ hv (fun X hX => hs X (hJ hX))

theorem TailState.previous_ray_past {α t : ℝ} {c v : Point} (S : TailState α t c v)
    (T : ℝ) {w : Point} (hv : det2 v w≠0)
    (X : ℝ) (ht : t≤X) (hX : X<T) :
    S.net.F (X,0)∈pastZone α (rayAt c v t T) v w := by
  rw [S.tail X ht,rayAt_rebase c v t T X]
  change normal α v w (pSub (rayAt (rayAt c v t T) v T X) (rayAt c v t T))<0 ∧
    normal (1/α) v w (pSub (rayAt (rayAt c v t T) v T X) (rayAt c v t T))<0
  rw [rayAt_sub,normal_scale,normal_scale,normal_v _ hv,normal_v _ hv,mul_one]
  exact ⟨sub_neg.mpr hX,sub_neg.mpr hX⟩

/-- The initial affine chart has determinant -1 and no hidden layers. -/
def startAffine (η C : ℝ) : Affine := ⟨η,1,1,0,C,0⟩
def startInverse (η C : ℝ) : Affine := ⟨0,1,1,-η,0,-C⟩

theorem startInverse_left (η C : ℝ) (z : Point) :
    (startInverse η C).run ((startAffine η C).run z)=z := by
  apply Prod.ext <;> dsimp [startAffine,startInverse,Affine.run] <;> ring

theorem startInverse_right (η C : ℝ) (z : Point) :
    (startAffine η C).run ((startInverse η C).run z)=z := by
  apply Prod.ext <;> dsimp [startAffine,startInverse,Affine.run] <;> ring

def startTail (α η C : ℝ) : TailState α 0 (C,0) (η,1) where
  net := ⟨(startAffine η C).run,(startInverse η C).run,0,
    (startAffine η C).continuous_run,(startInverse η C).continuous_run,
    startInverse_left η C,startInverse_right η C,compiles_affine α _,compiles_affine α _⟩
  tail X hX := by
    apply Prod.ext <;> dsimp [startAffine,Affine.run,rayAt,pAdd,pScale] <;> ring
  patch := ⟨startAffine η C,Set.univ,isOpen_univ,by simp,by intro z hz; rfl,
    by simp [startAffine,Affine.det]⟩

end CW2
