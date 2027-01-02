import CW2.OneLayerNet

noncomputable section
namespace CW2

def pAdd (a b : Point) : Point := (a.1+b.1,a.2+b.2)
def pSub (a b : Point) : Point := (a.1-b.1,a.2-b.2)
def pScale (r : ℝ) (a : Point) : Point := (r*a.1,r*a.2)
def det2 (v w : Point) : ℝ := v.1*w.2-v.2*w.1

/-- Coordinates on two noncollinear tangents: normal β takes value 1 on v
and β on w. -/
def normal (β : ℝ) (v w z : Point) : ℝ :=
  det2 z (pSub w (pScale β v))/det2 v w

theorem normal_v (β : ℝ) {v w : Point} (hv : det2 v w ≠ 0) :
    normal β v w v = 1 := by
  dsimp [normal,pSub,pScale,det2] at *
  field_simp [hv] <;> ring

theorem normal_w (β : ℝ) {v w : Point} (hv : det2 v w ≠ 0) :
    normal β v w w = β := by
  have h : det2 w (pSub w (pScale β v)) = β*det2 v w := by
    dsimp [pSub,pScale,det2]; ring
  rw [normal,h,mul_div_cancel_right₀ _ hv]

theorem normal_scale (β r : ℝ) (v w z : Point) :
    normal β v w (pScale r z) = r*normal β v w z := by
  dsimp [normal,pSub,pScale,det2]; ring

theorem normal_add (β : ℝ) (v w x y : Point) :
    normal β v w (pAdd x y) = normal β v w x+normal β v w y := by
  dsimp [normal,pSub,pScale,pAdd,det2]; ring

theorem normal_sub (β : ℝ) (v w x y : Point) :
    normal β v w (pSub x y) = normal β v w x-normal β v w y := by
  dsimp [normal,pSub,pScale,det2]; ring

def coords (α : ℝ) (v w z : Point) : Point :=
  (normal α v w z,normal (1/α) v w z)

def uncoords (α : ℝ) (v w z : Point) : Point :=
  let b := (z.2-z.1)/(1/α-α)
  pAdd (pScale (z.1-α*b) v) (pScale b w)

theorem discr_pos {α : ℝ} (ha : 0<α) (hb : α<1) : 0 < 1/α-α := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ ha).mpr
  nlinarith [mul_pos ha (sub_pos.mpr hb)]

theorem normal_repr (β : ℝ) (v w z : Point) :
    normal β v w z = det2 z w/det2 v w+β*(det2 v z/det2 v w) := by
  have h : det2 z (pSub w (pScale β v))=det2 z w+β*det2 v z := by
    dsimp [det2,pSub,pScale]; ring
  rw [normal,h,add_div,mul_div_assoc]

@[simp] theorem coords_uncoords {α : ℝ} (ha : 0<α) (hb : α<1)
    {v w : Point} (hv : det2 v w ≠ 0) (z : Point) :
    coords α v w (uncoords α v w z) = z := by
  simp only [coords,uncoords,normal_add,normal_scale,normal_v _ hv,normal_w _ hv]
  apply Prod.ext
  · dsimp; ring
  · let b := (z.2-z.1)/(1/α-α)
    have he : b*(1/α-α)=z.2-z.1 := div_mul_cancel₀ _ (discr_pos ha hb).ne'
    change (z.1-α*b)*1+b*(1/α)=z.2
    linear_combination he

theorem coord_decomp {v w : Point} (hv : det2 v w≠0) (z : Point) :
    pAdd (pScale (det2 z w/det2 v w) v) (pScale (det2 v z/det2 v w) w)=z := by
  apply Prod.ext
  · change (det2 z w/det2 v w)*v.1+(det2 v z/det2 v w)*w.1=z.1
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
    have he : det2 z w*v.1+det2 v z*w.1=z.1*det2 v w := by dsimp [det2]; ring
    rw [he,mul_div_cancel_right₀ _ hv]
  · change (det2 z w/det2 v w)*v.2+(det2 v z/det2 v w)*w.2=z.2
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
    have he : det2 z w*v.2+det2 v z*w.2=z.2*det2 v w := by dsimp [det2]; ring
    rw [he,mul_div_cancel_right₀ _ hv]

@[simp] theorem uncoords_coords {α : ℝ} (ha : 0<α) (hb : α<1)
    {v w : Point} (hv : det2 v w ≠ 0) (z : Point) :
    uncoords α v w (coords α v w z) = z := by
  let a := det2 z w/det2 v w
  let b := det2 v z/det2 v w
  have he : coords α v w z=(a+α*b,a+(1/α)*b) := by simp [coords,normal_repr,a,b]
  have hb' : ((a+(1/α)*b)-(a+α*b))/(1/α-α)=b := by
    rw [show (a+(1/α)*b)-(a+α*b)=(1/α-α)*b by ring,mul_comm,mul_div_cancel_right₀ _ (discr_pos ha hb).ne']
  rw [he]
  change pAdd (pScale (a+α*b-α*(((a+(1/α)*b)-(a+α*b))/(1/α-α))) v)
    (pScale (((a+(1/α)*b)-(a+α*b))/(1/α-α)) w)=z
  rw [hb',add_sub_cancel_right]
  exact coord_decomp hv z

/-- The single layer is identity on the common past wedge. Its future branch
has determinant one and maps the incoming tangent to the prescribed one. -/
def cornerCore (α : ℝ) (z : Point) : Point :=
  (-(rho α (-z.1)),rho α z.2/α)

def cornerCoreInv (α : ℝ) (z : Point) : Point :=
  (-(invRho α (-z.1)),invRho α (α*z.2))

@[simp] theorem cornerCoreInv_core {α : ℝ} (ha : 0<α) (hb : α<1) (z : Point) :
    cornerCoreInv α (cornerCore α z)=z := by
  simp only [cornerCoreInv,cornerCore,neg_neg,invRho_rho ha hb]
  have h : α*(rho α z.2/α)=rho α z.2 := by field_simp [ha.ne']
  simp [h,invRho_rho ha hb]

@[simp] theorem cornerCore_coreInv {α : ℝ} (ha : 0<α) (hb : α<1) (z : Point) :
    cornerCore α (cornerCoreInv α z)=z := by
  simp only [cornerCoreInv,cornerCore,neg_neg,rho_invRho ha hb]
  apply Prod.ext <;> dsimp <;> field_simp [ha.ne'] <;> ring

def corner (α : ℝ) (c v w z : Point) : Point :=
  pAdd c (uncoords α v w (cornerCore α (coords α v w (pSub z c))))

def cornerInv (α : ℝ) (c v w z : Point) : Point :=
  pAdd c (uncoords α v w (cornerCoreInv α (coords α v w (pSub z c))))

theorem pSub_add_left (a b : Point) : pSub (pAdd a b) a=b := by
  simp [pSub,pAdd]

theorem pAdd_sub_cancel (a z : Point) : pAdd a (pSub z a)=z := by
  apply Prod.ext <;> dsimp [pAdd,pSub] <;> ring

@[simp] theorem cornerInv_corner {α : ℝ} (ha : 0<α) (hb : α<1)
    (c : Point) {v w : Point} (hv : det2 v w ≠ 0) (z : Point) :
    cornerInv α c v w (corner α c v w z)=z := by
  simp only [cornerInv,corner,pSub_add_left,coords_uncoords ha hb hv,
    cornerCoreInv_core ha hb,uncoords_coords ha hb hv,pAdd_sub_cancel]

@[simp] theorem corner_cornerInv {α : ℝ} (ha : 0<α) (hb : α<1)
    (c : Point) {v w : Point} (hv : det2 v w ≠ 0) (z : Point) :
    corner α c v w (cornerInv α c v w z)=z := by
  simp only [cornerInv,corner,pSub_add_left,coords_uncoords ha hb hv,
    cornerCore_coreInv ha hb,uncoords_coords ha hb hv,pAdd_sub_cancel]

theorem cornerCore_past {α : ℝ} (ha : 0<α) (hb : α<1) (z : Point)
    (h1 : z.1≤0) (h2 : z.2≤0) : cornerCore α z=z := by
  simp only [cornerCore,rho_of_nonneg hb.le (neg_nonneg.mpr h1),neg_neg,rho_of_nonpos hb.le h2]
  apply Prod.ext <;> dsimp <;> field_simp [ha.ne'] <;> ring

theorem cornerCore_future {α : ℝ} (hb : α<1) (z : Point)
    (h1 : 0≤z.1) (h2 : 0≤z.2) :
    cornerCore α z=(α*z.1,z.2/α) := by
  simp [cornerCore,rho_of_nonpos hb.le (neg_nonpos.mpr h1),rho_of_nonneg hb.le h2]

theorem corner_past {α : ℝ} (ha : 0<α) (hb : α<1) (c : Point)
    {v w : Point} (hv : det2 v w ≠ 0) (z : Point)
    (h1 : normal α v w (pSub z c)≤0)
    (h2 : normal (1/α) v w (pSub z c)≤0) :
    corner α c v w z=z := by
  rw [corner,cornerCore_past ha hb _ h1 h2,uncoords_coords ha hb hv,pAdd_sub_cancel]

def cornerLinear (α : ℝ) (v w z : Point) : Point :=
  let t := coords α v w z
  uncoords α v w (α*t.1,t.2/α)

theorem corner_future {α : ℝ} (hb : α<1) (c v w z : Point)
    (h1 : 0≤normal α v w (pSub z c))
    (h2 : 0≤normal (1/α) v w (pSub z c)) :
    corner α c v w z = pAdd c (cornerLinear α v w (pSub z c)) := by
  rw [corner,cornerCore_future hb _ h1 h2,cornerLinear]

theorem cornerLinear_v {α : ℝ} (ha : 0<α) (hb : α<1)
    {v w : Point} (hv : det2 v w ≠0) :
    cornerLinear α v w v=w := by
  have he : coords α v w v=(1,1) := by simp [coords,normal_v _ hv]
  have hw : coords α v w w=(α,1/α) := by simp [coords,normal_w _ hv]
  simp only [cornerLinear,he,Prod.fst,Prod.snd,mul_one]
  rw [←hw,uncoords_coords ha hb hv]

theorem det_coords (α : ℝ) {v w : Point} (hv : det2 v w≠0) (x y : Point) :
    det2 (coords α v w x) (coords α v w y) =
      ((1/α-α)/det2 v w)*det2 x y := by
  simp only [coords,normal_repr,det2]
  -- Introduce the four barycentric coefficients before cancelling the common determinant.
  change (det2 x w/det2 v w+α*(det2 v x/det2 v w))*
      (det2 y w/det2 v w+(1/α)*(det2 v y/det2 v w))-
    (det2 x w/det2 v w+(1/α)*(det2 v x/det2 v w))*
      (det2 y w/det2 v w+α*(det2 v y/det2 v w))=_
  have he : det2 x w*det2 v y-det2 v x*det2 y w=det2 v w*det2 x y := by
    dsimp [det2]; ring
  calc
    _ = (1/α-α)*((det2 x w/det2 v w)*(det2 v y/det2 v w)-
        (det2 v x/det2 v w)*(det2 y w/det2 v w)) := by ring
    _ = (1/α-α)*(det2 x y/det2 v w) := by
      rw [div_mul_div_comm,div_mul_div_comm,←sub_div,he,mul_div_mul_left _ _ hv]
    _ = _ := by dsimp [det2]; ring

theorem cornerLinear_det {α : ℝ} (ha : 0<α) (hb : α<1)
    {v w : Point} (hv : det2 v w ≠0) (x y : Point) :
    det2 (cornerLinear α v w x) (cornerLinear α v w y) = det2 x y := by
  have he (z : Point) : coords α v w (cornerLinear α v w z) =
      (α*(coords α v w z).1,(coords α v w z).2/α) :=
    coords_uncoords ha hb hv _
  have hx := det_coords α hv (cornerLinear α v w x) (cornerLinear α v w y)
  rw [he,he] at hx
  have hxy : det2 (α*(coords α v w x).1,(coords α v w x).2/α)
      (α*(coords α v w y).1,(coords α v w y).2/α) =
      det2 (coords α v w x) (coords α v w y) := by
    dsimp [det2]; field_simp [ha.ne'] <;> ring
  rw [hxy,det_coords α hv] at hx
  exact (mul_left_cancel₀ (div_ne_zero (discr_pos ha hb).ne' hv) hx).symm

/-- Linear coordinates with an affine basepoint. -/
def encode (α : ℝ) (c v w : Point) : Affine :=
  let a := (w.2-α*v.2)/det2 v w
  let b := -(w.1-α*v.1)/det2 v w
  let d := (w.2-(1/α)*v.2)/det2 v w
  let e := -(w.1-(1/α)*v.1)/det2 v w
  ⟨a,b,d,e,-(a*c.1+b*c.2),-(d*c.1+e*c.2)⟩

theorem encode_eval (α : ℝ) (c v w z : Point) :
    (encode α c v w).run z=coords α v w (pSub z c) := by
  apply Prod.ext <;> dsimp [encode,Affine.run,coords,normal,pSub,pScale,det2] <;> ring

def decode (α : ℝ) (c v w : Point) : Affine :=
  let a := uncoords α v w (1,0)
  let b := uncoords α v w (0,1)
  ⟨a.1,b.1,a.2,b.2,c.1,c.2⟩

theorem decode_eval (α : ℝ) (c v w z : Point) :
    (decode α c v w).run z=pAdd c (uncoords α v w z) := by
  apply Prod.ext <;> dsimp [decode,Affine.run,uncoords,pAdd,pScale] <;> ring

theorem compiles_cornerCore (α : ℝ) : Compiles α 1 (cornerCore α) := by
  let A : Affine := ⟨-1,0,0,1,0,0⟩
  let B : Affine := ⟨-1,0,0,1/α,0,0⟩
  have he : cornerCore α=oneLayer α A B := by
    funext z; simp [A,B,oneLayer,Affine.run,cornerCore]; ring
  rw [he]; exact compiles_oneLayer α A B

theorem compiles_cornerCoreInv {α : ℝ} (ha : 0<α) (hb : α<1) :
    Compiles α 1 (cornerCoreInv α) := by
  let A : Affine := ⟨1,0,0,-α,0,0⟩
  let B : Affine := ⟨1/α,0,0,-1/α,0,0⟩
  have he : cornerCoreInv α=oneLayer α A B := by
    funext z
    rw [cornerCoreInv,invRho_via_rho ha hb,invRho_via_rho ha hb]
    simp [A,B,oneLayer,Affine.run] <;> ring <;> simp
  rw [he]; exact compiles_oneLayer α A B

theorem compiles_corner (α : ℝ) (c v w : Point) : Compiles α 1 (corner α c v w) := by
  have h := compiles_seq
    (compiles_seq (compiles_affine α (encode α c v w)) (compiles_cornerCore α))
    (compiles_affine α (decode α c v w))
  have hf : corner α c v w =
      (decode α c v w).run ∘ (cornerCore α ∘ (encode α c v w).run) := by
    funext z; simp [corner,encode_eval,decode_eval]
  rw [hf]; simpa using h

theorem compiles_cornerInv {α : ℝ} (ha : 0<α) (hb : α<1) (c v w : Point) :
    Compiles α 1 (cornerInv α c v w) := by
  have h := compiles_seq
    (compiles_seq (compiles_affine α (encode α c v w)) (compiles_cornerCoreInv ha hb))
    (compiles_affine α (decode α c v w))
  have hf : cornerInv α c v w =
      (decode α c v w).run ∘ (cornerCoreInv α ∘ (encode α c v w).run) := by
    funext z; simp [cornerInv,encode_eval,decode_eval]
  rw [hf]; simpa using h

end CW2
