import CW2.Corner

noncomputable section
namespace CW2

def Affine.det (A : Affine) : ℝ := A.a*A.d-A.b*A.c

theorem Affine.det_after (A B : Affine) : (A.after B).det=A.det*B.det := by
  dsimp [det,after]; ring

def Affine.linear (A : Affine) (z : Point) : Point :=
  (A.a*z.1+A.b*z.2,A.c*z.1+A.d*z.2)

theorem Affine.run_add (A : Affine) (z u : Point) :
    A.run (pAdd z u)=pAdd (A.run z) (A.linear u) := by
  apply Prod.ext <;> dsimp [Affine.run,Affine.linear,pAdd] <;> ring

theorem Affine.linear_det (A : Affine) :
    det2 (A.linear (1,0)) (A.linear (0,1))=A.det := by
  simp [Affine.linear,Affine.det,det2,mul_comm]

theorem pSub_add_right (a b : Point) : pSub (pAdd a b) b=a := by
  simp [pSub,pAdd]

theorem cornerLinear_zero (α : ℝ) (v w : Point) :
    cornerLinear α v w (0,0)=(0,0) := by
  simp [cornerLinear,coords,uncoords,normal,pAdd,pScale,pSub,det2]

theorem cornerLinear_scale (α t : ℝ) (v w z : Point) :
    cornerLinear α v w (pScale t z)=pScale t (cornerLinear α v w z) := by
  simp only [cornerLinear,coords,normal_scale]
  apply Prod.ext <;> dsimp [uncoords,pScale,pAdd] <;> ring

def futureAffine (α : ℝ) (c v w : Point) : Affine :=
  (decode α c v w).after
    ((⟨α,0,0,1/α,0,0⟩ : Affine).after (encode α c v w))

theorem futureAffine_eval (α : ℝ) (c v w z : Point) :
    (futureAffine α c v w).run z=pAdd c (cornerLinear α v w (pSub z c)) := by
  unfold futureAffine
  rw [Affine.run_after,Affine.run_after,decode_eval,encode_eval]
  simp [Affine.run,cornerLinear,div_eq_mul_inv,mul_comm]

theorem futureAffine_linear (α : ℝ) (c v w z : Point) :
    (futureAffine α c v w).linear z=cornerLinear α v w z := by
  have h := (futureAffine α c v w).run_add c z
  rw [futureAffine_eval,futureAffine_eval,pSub_add_left] at h
  have hz : pSub c c=(0,0) := by simp [pSub]
  rw [hz,cornerLinear_zero] at h
  have he : pAdd c (0,0)=c := by simp [pAdd]
  rw [he] at h
  have hh := congrArg (fun a : Point => pSub a c) h
  simpa only [pSub_add_left] using hh.symm

theorem futureAffine_det {α : ℝ} (ha : 0<α) (hb : α<1) (c : Point)
    {v w : Point} (hv : det2 v w≠0) :
    (futureAffine α c v w).det=1 := by
  rw [←Affine.linear_det,futureAffine_linear,futureAffine_linear,cornerLinear_det ha hb hv]
  norm_num [det2]

theorem corner_ray {α : ℝ} (ha : 0<α) (hb : α<1) (c : Point)
    {v w : Point} (hv : det2 v w≠0) {t : ℝ} (ht : 0≤t) :
    corner α c v w (pAdd c (pScale t v))=pAdd c (pScale t w) := by
  rw [corner_future hb c v w _,
    pSub_add_left,cornerLinear_scale,cornerLinear_v ha hb hv]
  all_goals rw [pSub_add_left,normal_scale,normal_v _ hv,mul_one]; exact ht

theorem corner_past_ray {α : ℝ} (ha : 0<α) (hb : α<1) (c : Point)
    {v w : Point} (hv : det2 v w≠0) {t : ℝ} (ht : t≤0) :
    corner α c v w (pAdd c (pScale t v))=pAdd c (pScale t v) := by
  apply corner_past ha hb c hv <;>
    rw [pSub_add_left,normal_scale,normal_v _ hv,mul_one] <;> exact ht

@[fun_prop] theorem continuous_corner (α : ℝ) (c v w : Point) :
    Continuous (corner α c v w) := by
  unfold corner cornerCore uncoords coords normal pAdd pSub pScale det2 rho
  fun_prop

@[fun_prop] theorem continuous_cornerInv (α : ℝ) (c v w : Point) :
    Continuous (cornerInv α c v w) := by
  unfold cornerInv cornerCoreInv uncoords coords normal pAdd pSub pScale det2 invRho
  fun_prop

def pastZone (α : ℝ) (c v w : Point) : Set Point :=
  {z | normal α v w (pSub z c)<0 ∧ normal (1/α) v w (pSub z c)<0}

def futureZone (α : ℝ) (c v w : Point) : Set Point :=
  {z | 0<normal α v w (pSub z c) ∧ 0<normal (1/α) v w (pSub z c)}

theorem continuous_normal_sub (β : ℝ) (c v w : Point) :
    Continuous (fun z => normal β v w (pSub z c)) := by
  unfold normal pSub pScale det2
  fun_prop

theorem pastZone_open (α : ℝ) (c v w : Point) : IsOpen (pastZone α c v w) :=
  (isOpen_lt (continuous_normal_sub α c v w) continuous_const).inter
    (isOpen_lt (continuous_normal_sub (1/α) c v w) continuous_const)

theorem futureZone_open (α : ℝ) (c v w : Point) : IsOpen (futureZone α c v w) :=
  (isOpen_lt continuous_const (continuous_normal_sub α c v w)).inter
    (isOpen_lt continuous_const (continuous_normal_sub (1/α) c v w))

/-- An affine chart defined on an open neighborhood of the indicated
horizontal interval. The determinant is explicitly part of the proved
local geometric invariant, not an assumed property of a network. -/
structure AffinePatch (F : Point→Point) (J : Set ℝ) where
  A : Affine
  O : Set Point
  openO : IsOpen O
  contains : ∀ t∈J, (t,(0:ℝ))∈O
  chart : Set.EqOn F A.run O
  area : A.det = -1

def AffinePatch.restrict {F : Point→Point} {J J' : Set ℝ}
    (p : AffinePatch F J) (h : J'⊆J) : AffinePatch F J' :=
  ⟨p.A,p.O,p.openO,fun t ht => p.contains t (h ht),p.chart,p.area⟩

def AffinePatch.preserve {α : ℝ} (ha : 0<α) (hb : α<1)
    {F : Point→Point} (hF : Continuous F) {J : Set ℝ} (p : AffinePatch F J)
    (c : Point) {v w : Point} (hv : det2 v w≠0)
    (hs : ∀ t∈J, F (t,0)∈pastZone α c v w) :
    AffinePatch (corner α c v w ∘ F) J where
  A := p.A
  O := p.O ∩ F ⁻¹' (pastZone α c v w)
  openO := p.openO.inter ((pastZone_open α c v w).preimage hF)
  contains t ht := ⟨p.contains t ht,hs t ht⟩
  chart z hz := by
    have h : F z∈pastZone α c v w := hz.2
    change normal α v w (pSub (F z) c)<0 ∧ normal (1/α) v w (pSub (F z) c)<0 at h
    change corner α c v w (F z)=p.A.run z
    rw [corner_past ha hb c hv _ h.1.le h.2.le,p.chart hz.1]
  area := p.area

def AffinePatch.advance {α : ℝ} (ha : 0<α) (hb : α<1)
    {F : Point→Point} (hF : Continuous F) {J : Set ℝ} (p : AffinePatch F J)
    (c : Point) {v w : Point} (hv : det2 v w≠0)
    (hs : ∀ t∈J, F (t,0)∈futureZone α c v w) :
    AffinePatch (corner α c v w ∘ F) J where
  A := (futureAffine α c v w).after p.A
  O := p.O ∩ F ⁻¹' (futureZone α c v w)
  openO := p.openO.inter ((futureZone_open α c v w).preimage hF)
  contains t ht := ⟨p.contains t ht,hs t ht⟩
  chart z hz := by
    have h : F z∈futureZone α c v w := hz.2
    change 0<normal α v w (pSub (F z) c) ∧ 0<normal (1/α) v w (pSub (F z) c) at h
    change corner α c v w (F z)=((futureAffine α c v w).after p.A).run z
    rw [corner_future hb c v w _ h.1.le h.2.le,Affine.run_after,←p.chart hz.1,futureAffine_eval]
  area := by rw [Affine.det_after,futureAffine_det ha hb c hv,p.area,one_mul]

/-- Exact invertible actual maps, with depth bounds derived by composition. -/
structure Reversible (α : ℝ) where
  F : Point→Point
  I : Point→Point
  cost : ℕ
  contF : Continuous F
  contI : Continuous I
  left : ∀ z, I (F z)=z
  right : ∀ z, F (I z)=z
  compF : Compiles α cost F
  compI : Compiles α cost I

def Reversible.after {α : ℝ} (G F : Reversible α) : Reversible α where
  F := G.F ∘ F.F
  I := F.I ∘ G.I
  cost := F.cost+G.cost
  contF := G.contF.comp F.contF
  contI := F.contI.comp G.contI
  left z := by simp [Function.comp_apply,G.left,F.left]
  right z := by simp [Function.comp_apply,F.right,G.right]
  compF := compiles_seq F.compF G.compF
  compI := by simpa [Nat.add_comm] using compiles_seq G.compI F.compI

def Reversible.bend {α : ℝ} (ha : 0<α) (hb : α<1)
    (c : Point) {v w : Point} (hv : det2 v w≠0) : Reversible α where
  F := corner α c v w
  I := cornerInv α c v w
  cost := 1
  contF := continuous_corner ..
  contI := continuous_cornerInv ..
  left := cornerInv_corner ha hb c hv
  right := corner_cornerInv ha hb c hv
  compF := compiles_corner α c v w
  compI := compiles_cornerInv ha hb c v w

end CW2
