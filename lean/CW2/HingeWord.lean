import CW2.Network

noncomputable section

namespace CW2

/-- A finite hinge expansion, with an explicit free affine part. -/
structure HingeSum where
  constant : ℝ
  slope : ℝ
  knots : List (ℝ × ℝ)

def hingeTerms : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (t,k)::l, x => k*max (x-t) 0 + hingeTerms l x

def HingeSum.run (h : HingeSum) (x : ℝ) : ℝ :=
  h.constant + h.slope*x + hingeTerms h.knots x

def shearY (g : ℝ → ℝ) (x : Point) : Point := (x.1,x.2+g x.1)
def shearX (g : ℝ → ℝ) (x : Point) : Point := (x.1+g x.2,x.2)

theorem compiles_hingeTerms {α : ℝ} (ha : 0 < α) (hb : α < 1) (l : List (ℝ × ℝ)) :
    Compiles α (2*l.length) (shearY (hingeTerms l)) := by
  induction l with
  | nil =>
    have eqf : shearY (hingeTerms []) = Affine.ident.run := by
      funext x; simp [shearY,hingeTerms]
    rw [eqf]; exact compiles_affine α Affine.ident
  | cons z l ih =>
    rcases z with ⟨t,k⟩
    have h := compiles_seq (compiles_hingeY ha hb t k) ih
    have eqf : shearY (hingeTerms ((t,k)::l)) = shearY (hingeTerms l) ∘ hingeY t k := by
      funext x; simp [shearY,hingeY,hingeTerms,add_assoc]
    rw [eqf]
    convert h using 1 <;> simp [Nat.mul_add,Nat.add_comm]

theorem compiles_shearY {α : ℝ} (ha : 0 < α) (hb : α < 1) (h : HingeSum) :
    Compiles α (2*h.knots.length) (shearY h.run) := by
  let A : Affine := ⟨1,0,h.slope,1,0,h.constant⟩
  have hc := compiles_seq (compiles_affine α A) (compiles_hingeTerms ha hb h.knots)
  have eqf : shearY h.run = shearY (hingeTerms h.knots) ∘ A.run := by
    funext x; apply Prod.ext <;> dsimp [shearY,HingeSum.run,Affine.run,A] <;> ring
  rw [eqf]
  simpa using hc

theorem compiles_shearX {α : ℝ} (ha : 0 < α) (hb : α < 1) (h : HingeSum) :
    Compiles α (2*h.knots.length) (shearX h.run) := by
  have hc := compiles_seq (compiles_seq (compiles_affine α Affine.swap)
    (compiles_shearY ha hb h)) (compiles_affine α Affine.swap)
  have eqf : shearX h.run = Affine.swap.run ∘ (shearY h.run ∘ Affine.swap.run) := by
    funext x; simp [shearX,shearY,Function.comp_def]
  rw [eqf]; simpa using hc

def tent (B a : ℝ) := B*(1-|a|)
def henon (θ B : ℝ) (x : Point) : Point := (tent B x.1-θ*x.2,x.1)
def unhenon (θ B : ℝ) (x : Point) : Point := (x.2,(tent B x.2-x.1)/θ)

@[simp] theorem unhenon_henon {θ : ℝ} (ht : θ ≠ 0) (B : ℝ) (x : Point) :
    unhenon θ B (henon θ B x) = x := by
  apply Prod.ext <;> dsimp [unhenon,henon] <;> field_simp <;> ring

@[simp] theorem henon_unhenon {θ : ℝ} (ht : θ ≠ 0) (B : ℝ) (x : Point) :
    henon θ B (unhenon θ B x) = x := by
  apply Prod.ext <;> dsimp [unhenon,henon] <;> field_simp <;> ring

theorem tent_as_hinge (B a : ℝ) : tent B a = B+B*a-2*B*max a 0 := by
  rcases le_total 0 a with h | h
  · rw [tent,abs_of_nonneg h,max_eq_left h]; ring
  · rw [tent,abs_of_nonpos h,max_eq_right h]; ring

theorem compiles_henon {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (ht : θ ≠ 0) (B : ℝ) :
    Compiles α 2 (henon θ B) := by
  let A : Affine := ⟨B,-θ,1,0,B,0⟩
  have hc := compiles_seq (compiles_hingeY ha hb 0 (2*B/θ)) (compiles_affine α A)
  have eqf : henon θ B = A.run ∘ hingeY 0 (2*B/θ) := by
    funext x; apply Prod.ext <;> dsimp [A,henon,Affine.run,hingeY]
    · rw [tent_as_hinge]; simp only [sub_zero]; field_simp; ring
    · ring
  rw [eqf]; simpa using hc

theorem compiles_unhenon {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (ht : θ ≠ 0)
    (B : ℝ) : Compiles α 2 (unhenon θ B) := by
  let A : Affine := ⟨0,1,-(1/θ),B/θ,0,B/θ⟩
  have hc := compiles_seq (compiles_affine α A) (compiles_hingeY ha hb 0 (-(2*B/θ)))
  have eqf : unhenon θ B = hingeY 0 (-(2*B/θ)) ∘ A.run := by
    funext x; apply Prod.ext <;> dsimp [A,unhenon,Affine.run,hingeY]
    · ring
    · rw [tent_as_hinge]; simp only [zero_mul,one_mul,zero_add,add_zero,sub_zero]
      field_simp; ring
  rw [eqf]; simpa using hc

def henWord (θ : ℝ) : List ℝ → Point → Point
  | [] => id
  | b::l => henWord θ l ∘ henon θ b

def unhenWord (θ : ℝ) : List ℝ → Point → Point
  | [] => id
  | b::l => unhenon θ b ∘ unhenWord θ l

@[simp] theorem unhenWord_henWord {θ : ℝ} (ht : θ ≠ 0) (l : List ℝ) (x : Point) :
    unhenWord θ l (henWord θ l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => simp [unhenWord,henWord,ih,ht]

@[simp] theorem henWord_unhenWord {θ : ℝ} (ht : θ ≠ 0) (l : List ℝ) (x : Point) :
    henWord θ l (unhenWord θ l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => simp [unhenWord,henWord,ih,ht]

theorem compiles_id (α : ℝ) : Compiles α 0 id := by
  have h : (id : Point → Point) = Affine.ident.run := by ext p <;> simp
  rw [h]; apply compiles_affine

theorem compiles_henWord {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (ht : θ ≠ 0)
    (l : List ℝ) : Compiles α (2*l.length) (henWord θ l) := by
  induction l with
  | nil => simpa [henWord] using compiles_id α
  | cons b l ih =>
    simpa [henWord,Nat.mul_add,Nat.add_comm] using compiles_seq (compiles_henon ha hb ht b) ih

theorem compiles_unhenWord {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (ht : θ ≠ 0)
    (l : List ℝ) : Compiles α (2*l.length) (unhenWord θ l) := by
  induction l with
  | nil => simpa [unhenWord] using compiles_id α
  | cons b l ih =>
    simpa [unhenWord,Nat.mul_add] using compiles_seq ih (compiles_unhenon ha hb ht b)

/-- Vertical translation in encoded space. -/
def liftP (e : ℝ) (x : Point) : Point := (x.1,x.2+e)
def reader (θ : ℝ) (l : List ℝ) (e : ℝ) : Point → Point :=
  unhenWord θ l ∘ (liftP e ∘ henWord θ l)

@[simp] theorem reader_inverse {θ : ℝ} (ht : θ ≠ 0) (l : List ℝ) (e : ℝ) (x : Point) :
    reader θ l (-e) (reader θ l e x) = x := by
  simp only [reader,Function.comp_apply,henWord_unhenWord ht]
  simp [liftP,unhenWord_henWord ht]

theorem compiles_liftP (α e : ℝ) : Compiles α 0 (liftP e) := by
  let A : Affine := ⟨1,0,0,1,0,e⟩
  have ha : liftP e = A.run := by funext x; simp [A,liftP,Affine.run]
  rw [ha]; apply compiles_affine

theorem compiles_reader {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (ht : θ ≠ 0)
    (l : List ℝ) (e : ℝ) : Compiles α (4*l.length) (reader θ l e) := by
  have hc := compiles_seq (compiles_seq (compiles_henWord ha hb ht l) (compiles_liftP α e))
    (compiles_unhenWord ha hb ht l)
  convert hc using 1 <;> simp [reader] <;> omega

def deposit (θ : ℝ) (l : List ℝ) (e : ℝ) (h : HingeSum) : Point → Point :=
  reader θ l (-e) ∘ (shearX h.run ∘ reader θ l e)

theorem compiles_deposit {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (ht : θ ≠ 0)
    (l : List ℝ) (e : ℝ) (h : HingeSum) :
    Compiles α (8*l.length+2*h.knots.length) (deposit θ l e h) := by
  have hc := compiles_seq (compiles_seq (compiles_reader ha hb ht l e)
    (compiles_shearX ha hb h)) (compiles_reader ha hb ht l (-e))
  convert hc using 1 <;> omega

/-- Exact cancellation does not need any slope hypothesis at a fold. -/
theorem deposit_inactive {θ : ℝ} (ht : θ ≠ 0) (l : List ℝ) (e : ℝ)
    (h : HingeSum) (z : Point) (hz : h.run (reader θ l e z).2 = 0) :
    deposit θ l e h z = z := by
  have he : shearX h.run (reader θ l e z) = reader θ l e z := by
    simp [shearX,hz]
  simp only [deposit,Function.comp_apply,he,reader_inverse ht]

end CW2
