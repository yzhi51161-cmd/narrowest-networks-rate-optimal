import CW2.HingeWord

noncomputable section
namespace CW2

/-- An affine map, two activations of the same slope, and an affine output
are a width-two network with exactly one hidden layer. -/
def oneLayer (α : ℝ) (A B : Affine) (z : Point) : Point :=
  B.run (rho α (A.run z).1,rho α (A.run z).2)

theorem compiles_oneLayer (α : ℝ) (A B : Affine) :
    Compiles α 1 (oneLayer α A B) := by
  intro K hK
  exact ⟨Net.layer A (Net.out B),by rfl,fun z hz => rfl⟩

def invRho (α t : ℝ) := min t (t/α)

theorem invRho_via_rho {α : ℝ} (ha : 0<α) (hb : α<1) (t : ℝ) :
    invRho α t = -(rho α (-t))/α := by
  rcases le_total 0 t with ht|ht
  · have he : t≤t/α := (le_div_iff₀ ha).2 (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hb.le)])
    rw [invRho,min_eq_left he,rho_of_nonpos hb.le (neg_nonpos.mpr ht)]
    field_simp [ha.ne'] <;> ring
  · have he : t/α≤t := (div_le_iff₀ ha).2 (by nlinarith [mul_nonneg (neg_nonneg.mpr ht) (sub_nonneg.mpr hb.le)])
    rw [invRho,min_eq_right he,rho_of_nonneg hb.le (neg_nonneg.mpr ht)]
    ring

theorem invRho_rho {α : ℝ} (ha : 0<α) (hb : α<1) (t : ℝ) :
    invRho α (rho α t) = t := by
  rw [invRho_via_rho ha hb,rho_flip ha.le hb.le]
  field_simp [ha.ne'] <;> ring

theorem rho_invRho {α : ℝ} (ha : 0<α) (hb : α<1) (t : ℝ) :
    rho α (invRho α t) = t := by
  rcases le_total 0 t with ht|ht
  · have he : t≤t/α := (le_div_iff₀ ha).2 (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hb.le)])
    rw [invRho,min_eq_left he,rho_of_nonneg hb.le ht]
  · have he : t/α≤t := (div_le_iff₀ ha).2 (by nlinarith [mul_nonneg (neg_nonneg.mpr ht) (sub_nonneg.mpr hb.le)])
    rw [invRho,min_eq_right he,rho_of_nonpos hb.le (div_nonpos_of_nonpos_of_nonneg ht ha.le)]
    field_simp [ha.ne'] <;> ring

/-- A reversible two-neuron lift of the tent, with opposite activations on
the regular branches. The auxiliary input is scaled by e. -/
def fastLift (α e B : ℝ) (z : Point) : Point :=
  let r := rho α z.1
  let s := rho α (-z.1+e*z.2)
  (B*(1-(r+s)/(1-α)),(r-s)/(1+α))

def fastU (α B : ℝ) (z : Point) : ℝ :=
  ((1-α)*(1-z.1/B)+(1+α)*z.2)/2

def fastV (α B : ℝ) (z : Point) : ℝ :=
  ((1-α)*(1-z.1/B)-(1+α)*z.2)/2

def fastInv (α e B : ℝ) (z : Point) : Point :=
  let r := invRho α (fastU α B z)
  let s := invRho α (fastV α B z)
  (r,(r+s)/e)

theorem fastU_lift {α e B : ℝ} (ha : 0<α) (hb : α<1) (hB : B≠0) (z : Point) :
    fastU α B (fastLift α e B z) = rho α z.1 := by
  dsimp [fastU,fastLift]
  field_simp [hB,show 1-α≠0 by linarith,show 1+α≠0 by positivity]
  ring

theorem fastV_lift {α e B : ℝ} (ha : 0<α) (hb : α<1) (hB : B≠0) (z : Point) :
    fastV α B (fastLift α e B z) = rho α (-z.1+e*z.2) := by
  dsimp [fastV,fastLift]
  field_simp [hB,show 1-α≠0 by linarith,show 1+α≠0 by positivity]
  ring

theorem fastInv_fastLift {α e B : ℝ} (ha : 0<α) (hb : α<1) (he : e≠0) (hB : B≠0)
    (z : Point) : fastInv α e B (fastLift α e B z)=z := by
  simp only [fastInv,fastU_lift ha hb hB,fastV_lift ha hb hB,invRho_rho ha hb]
  apply Prod.ext <;> dsimp <;> field_simp [he] <;> ring

theorem fastLift_fastInv {α e B : ℝ} (ha : 0<α) (hb : α<1) (he : e≠0) (hB : B≠0)
    (z : Point) : fastLift α e B (fastInv α e B z)=z := by
  have h1 : (fastInv α e B z).1=invRho α (fastU α B z) := rfl
  have h2 : -(fastInv α e B z).1+e*(fastInv α e B z).2=invRho α (fastV α B z) := by
    dsimp [fastInv]; field_simp [he]; ring
  simp only [fastLift]
  rw [h2,h1,rho_invRho ha hb,rho_invRho ha hb]
  apply Prod.ext <;> dsimp [fastU,fastV] <;> field_simp [hB,show 1-α≠0 by linarith,show 1+α≠0 by positivity] <;> ring

theorem compiles_fastLift (α e B : ℝ) :
    Compiles α 1 (fastLift α e B) := by
  let A : Affine := ⟨1,0,-1,e,0,0⟩
  let D : Affine := ⟨-B/(1-α),-B/(1-α),1/(1+α),-1/(1+α),B,0⟩
  have h : fastLift α e B = oneLayer α A D := by
    funext z
    simp only [fastLift,oneLayer,Affine.run,A,D,one_mul,zero_mul,add_zero,zero_add,neg_one_mul]
    apply Prod.ext <;> dsimp <;> ring
  rw [h]
  exact compiles_oneLayer α A D

theorem compiles_fastInv {α : ℝ} (ha : 0<α) (hb : α<1) (e B : ℝ) :
    Compiles α 1 (fastInv α e B) := by
  let A : Affine := ⟨(1-α)/(2*B),-(1+α)/2,(1-α)/(2*B),(1+α)/2,-(1-α)/2,-(1-α)/2⟩
  let D : Affine := ⟨-1/α,0,-1/(α*e),-1/(α*e),0,0⟩
  have h : fastInv α e B = oneLayer α A D := by
    funext z
    have hU : (A.run z).1 = -fastU α B z := by
      dsimp [A,Affine.run,fastU]; ring
    have hV : (A.run z).2 = -fastV α B z := by
      dsimp [A,Affine.run,fastV]; ring
    unfold oneLayer
    rw [hU,hV]
    simp only [fastInv,invRho_via_rho ha hb,D,Affine.run]
    apply Prod.ext <;> dsimp <;> ring
  rw [h]
  exact compiles_oneLayer α A D

def fastLiftWord (α e : ℝ) : List ℝ → Point→Point
  | [] => id
  | B::bs => fastLiftWord α e bs ∘ fastLift α e B

def fastInvWord (α e : ℝ) : List ℝ → Point→Point
  | [] => id
  | B::bs => fastInv α e B ∘ fastInvWord α e bs

theorem compiles_fastLiftWord (α e : ℝ) (bs : List ℝ) :
    Compiles α bs.length (fastLiftWord α e bs) := by
  induction bs with
  | nil => simpa [fastLiftWord] using compiles_id α
  | cons B bs ih =>
    simpa [fastLiftWord,Nat.add_comm] using compiles_seq (compiles_fastLift α e B) ih

theorem compiles_fastInvWord {α : ℝ} (ha : 0<α) (hb : α<1) (e : ℝ) (bs : List ℝ) :
    Compiles α bs.length (fastInvWord α e bs) := by
  induction bs with
  | nil => simpa [fastInvWord] using compiles_id α
  | cons B bs ih =>
    simpa [fastInvWord] using compiles_seq ih (compiles_fastInv ha hb e B)

def fastReader (α e : ℝ) (bs : List ℝ) (t : ℝ) : Point→Point :=
  fastInvWord α e bs ∘ (liftP t ∘ fastLiftWord α e bs)

theorem compiles_fastReader {α : ℝ} (ha : 0<α) (hb : α<1) (e : ℝ) (bs : List ℝ) (t : ℝ) :
    Compiles α (2*bs.length) (fastReader α e bs t) := by
  have h := compiles_seq
    (compiles_seq (compiles_fastLiftWord α e bs) (compiles_liftP α t))
    (compiles_fastInvWord ha hb e bs)
  convert h using 1 <;> omega

def fastDeposit (α e : ℝ) (bs : List ℝ) (t : ℝ) (H : HingeSum) : Point→Point :=
  fastReader α e bs (-t) ∘ (shearX H.run ∘ fastReader α e bs t)

theorem compiles_fastDeposit {α : ℝ} (ha : 0<α) (hb : α<1) (e : ℝ) (bs : List ℝ)
    (t : ℝ) (H : HingeSum) :
    Compiles α (4*bs.length+2*H.knots.length) (fastDeposit α e bs t H) := by
  have h := compiles_seq (compiles_seq (compiles_fastReader ha hb e bs t) (compiles_shearX ha hb H))
    (compiles_fastReader ha hb e bs (-t))
  convert h using 1 <;> omega

end CW2
