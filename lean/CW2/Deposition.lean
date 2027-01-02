import CW2.HingeWord

noncomputable section

namespace CW2

/-- Horizontal translation with variable amplitude specified at its starting point. -/
def bumpX (z : Point) (w : ℝ) : Point := (z.1+w,z.2)

/-- If the two samples of the reader have the same local translation, conjugacy
is a pure horizontal shear, exactly rather than to first order. -/
theorem deposit_on_branch {θ : ℝ} (ht : θ ≠ 0) (bs : List ℝ) (e : ℝ) (h : HingeSum)
    (z d : Point)
    (hz : reader θ bs e z = (z.1+d.1,z.2+d.2))
    (hz' : reader θ bs e (bumpX z (h.run (z.2+d.2))) =
      (z.1+h.run (z.2+d.2)+d.1,z.2+d.2)) :
    deposit θ bs e h z = bumpX z (h.run (z.2+d.2)) := by
  have he : shearX h.run (reader θ bs e z) =
      reader θ bs e (bumpX z (h.run (z.2+d.2))) := by
    rw [hz,hz']; dsimp [shearX]; congr 1 <;> ring
  simp only [deposit,Function.comp_apply,he,reader_inverse ht]

/-- On a guard where the complete displacement interval misses the teeth, the
conjugation cancels even if the reader crosses any number of folds. -/
theorem deposit_guard {θ : ℝ} (ht : θ ≠ 0) (bs : List ℝ) (e : ℝ)
    (h : HingeSum) (z : Point) (r : ℝ)
    (hd : |(reader θ bs e z).2-z.2| ≤ r)
    (hz : ∀ t, z.2-r ≤ t → t ≤ z.2+r → h.run t = 0) :
    deposit θ bs e h z = z := by
  apply deposit_inactive ht
  obtain ⟨ha,hb⟩ := abs_le.mp hd
  exact hz _ (by linarith) (by linarith)

def removeMark (m : ℝ → ℝ) (z : Point) := (z.1-m z.2,z.2)

def marked (m : ℝ → ℝ) (D : Point → Point) : Point → Point := removeMark m ∘ (D ∘ shearX m)

theorem marked_inactive (m : ℝ → ℝ) (D : Point → Point) (z : Point)
    (hd : D (shearX m z) = shearX m z) : marked m D z = z := by
  simp only [marked,Function.comp_apply,hd]
  simp [removeMark,shearX]

theorem marked_active (m : ℝ → ℝ) (D : Point → Point) (z : Point) (u : ℝ)
    (hd : D (shearX m z) = bumpX (shearX m z) u) : marked m D z = bumpX z u := by
  simp only [marked,Function.comp_apply,hd]
  apply Prod.ext <;> dsimp [bumpX,removeMark,shearX] <;> ring

/-- Return-independent static correction: each of the two possible readers,
after subtraction of the same mean, gives the signed half-difference. -/
theorem symmetric_readout (H : ℝ → ℝ) (p lam s : ℝ) (hs : s=1 ∨ s= -1) :
    H (p+s*lam) - (H (p+lam)+H (p-lam))/2 =
      (s/2)*(H (p+lam)-H (p-lam)) := by
  rcases hs with rfl | rfl
  · simp; ring
  · simp [sub_eq_add_neg]; ring

def HingeSum.translate (h : HingeSum) (u : ℝ) : HingeSum :=
  ⟨h.constant+h.slope*u,h.slope,h.knots.map fun z => (z.1-u,z.2)⟩

theorem hingeTerms_trans (l : List (ℝ × ℝ)) (u x : ℝ) :
    hingeTerms (l.map (fun z => (z.1-u,z.2))) x = hingeTerms l (x+u) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with ⟨t,k⟩
    simp only [List.map_cons,hingeTerms,ih]
    rw [show x-(t-u)=x+u-t by ring]

@[simp] theorem HingeSum.run_translate (h : HingeSum) (u x : ℝ) :
    (h.translate u).run x = h.run (x+u) := by
  simp [HingeSum.translate,HingeSum.run,hingeTerms_trans]; ring

@[simp] theorem HingeSum.translate_length (h : HingeSum) (u : ℝ) :
    (h.translate u).knots.length = h.knots.length := by simp [HingeSum.translate]

def HingeSum.scale (h : HingeSum) (s : ℝ) : HingeSum :=
  ⟨s*h.constant,s*h.slope,h.knots.map fun z => (z.1,s*z.2)⟩

theorem hingeTerms_scale (l : List (ℝ × ℝ)) (s x : ℝ) :
    hingeTerms (l.map (fun z => (z.1,s*z.2))) x = s*hingeTerms l x := by
  induction l with
  | nil => simp [hingeTerms]
  | cons z l ih =>
    rcases z with ⟨t,k⟩
    simp only [List.map_cons,hingeTerms,ih]; ring

@[simp] theorem HingeSum.run_scale (h : HingeSum) (s x : ℝ) :
    (h.scale s).run x = s*h.run x := by simp [HingeSum.scale,HingeSum.run,hingeTerms_scale]; ring

@[simp] theorem HingeSum.scale_length (h : HingeSum) (s : ℝ) :
    (h.scale s).knots.length = h.knots.length := by simp [HingeSum.scale]

def HingeSum.plus (g h : HingeSum) : HingeSum :=
  ⟨g.constant+h.constant,g.slope+h.slope,g.knots++h.knots⟩

theorem hingeTerms_append (l r : List (ℝ × ℝ)) (x : ℝ) :
    hingeTerms (l++r) x = hingeTerms l x+hingeTerms r x := by
  induction l with
  | nil => simp [hingeTerms]
  | cons z l ih =>
    rcases z with ⟨t,k⟩; simp [hingeTerms,ih,add_assoc]

@[simp] theorem HingeSum.run_plus (g h : HingeSum) (x : ℝ) :
    (g.plus h).run x = g.run x + h.run x := by
  simp [HingeSum.plus,HingeSum.run,hingeTerms_append]; ring

@[simp] theorem HingeSum.plus_length (g h : HingeSum) :
    (g.plus h).knots.length = g.knots.length+h.knots.length := by simp [HingeSum.plus]

def meanCorrection (h : HingeSum) (lam0 : ℝ) : HingeSum :=
  ((h.translate lam0).plus (h.translate (-lam0))).scale (-1/2)

theorem meanCorrection_run (h : HingeSum) (lam0 p : ℝ) :
    (meanCorrection h lam0).run p = -(h.run (p+lam0)+h.run (p-lam0))/2 := by
  simp [meanCorrection,sub_eq_add_neg]; ring

theorem meanCorrection_knots (h : HingeSum) (lam0 : ℝ) :
    (meanCorrection h lam0).knots.length = 2*h.knots.length := by
  simp [meanCorrection,two_mul]

/-- One marked reader pass plus its universal static correction. -/
def signedPass (m h : HingeSum) (θ : ℝ) (bs : List ℝ) (e lam0 : ℝ) : Point → Point :=
  shearX (meanCorrection h lam0).run ∘ marked m.run (deposit θ bs e h)

theorem compiles_signedPass {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (ht : θ ≠ 0)
    (m h : HingeSum) (bs : List ℝ) (e lam0 : ℝ) :
    Compiles α (8*bs.length+4*m.knots.length+6*h.knots.length)
      (signedPass m h θ bs e lam0) := by
  have left := compiles_shearX ha hb m
  have dep := compiles_deposit ha hb ht bs e h
  have right := compiles_shearX ha hb (m.scale (-1))
  have corr := compiles_shearX ha hb (meanCorrection h lam0)
  have H := compiles_seq (compiles_seq (compiles_seq left dep) right) corr
  have eqf : shearX (m.scale (-1)).run = removeMark m.run := by
    funext z; simp [shearX,removeMark,sub_eq_add_neg]
  rw [eqf] at H
  simp only [HingeSum.scale_length,meanCorrection_knots] at H
  convert H using 1 <;> omega

end CW2
