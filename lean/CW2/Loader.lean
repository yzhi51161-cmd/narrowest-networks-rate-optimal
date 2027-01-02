import CW2.HingeWord

noncomputable section

namespace CW2

def HingeSum.neg (g : HingeSum) : HingeSum :=
  ⟨-g.constant,-g.slope,g.knots.map (fun z => (z.1,-z.2))⟩

theorem hingeTerms_neg (l : List (ℝ × ℝ)) (x : ℝ) :
    hingeTerms (l.map (fun z => (z.1,-z.2))) x = -(hingeTerms l x) := by
  induction l with
  | nil => simp [hingeTerms]
  | cons z l ih => rcases z with ⟨t,k⟩; simp [hingeTerms,ih]; ring

@[simp] theorem HingeSum.run_neg (g : HingeSum) (x : ℝ) :
    g.neg.run x = -g.run x := by
  simp [HingeSum.neg,HingeSum.run,hingeTerms_neg]; ring

@[simp] theorem HingeSum.neg_length (g : HingeSum) :
    g.neg.knots.length = g.knots.length := by simp [HingeSum.neg]

/-- The first input is the position; the second is the small auxiliary coordinate. -/
def loader (g h : ℝ → ℝ) (z : Point) : Point :=
  (z.2 + g z.1, z.1 + h (z.2 + g z.1))

def unloader (g h : ℝ → ℝ) (z : Point) : Point :=
  (z.2 - h z.1, z.1 - g (z.2 - h z.1))

@[simp] theorem unloader_loader (g h : ℝ → ℝ) (z : Point) :
    unloader g h (loader g h z) = z := by simp [loader,unloader]

@[simp] theorem loader_unloader (g h : ℝ → ℝ) (z : Point) :
    loader g h (unloader g h z) = z := by simp [loader,unloader]

theorem compiles_loader {α : ℝ} (ha : 0 < α) (hb : α < 1) (g h : HingeSum) :
    Compiles α (2*g.knots.length+2*h.knots.length) (loader g.run h.run) := by
  have hc := compiles_seq (compiles_seq (compiles_shearY ha hb g)
    (compiles_affine α Affine.swap)) (compiles_shearY ha hb h)
  have he : loader g.run h.run = shearY h.run ∘ (Affine.swap.run ∘ shearY g.run) := by
    funext z; simp [loader,shearY,Function.comp_def]
  rw [he]; simpa using hc

theorem compiles_unloader {α : ℝ} (ha : 0 < α) (hb : α < 1) (g h : HingeSum) :
    Compiles α (2*h.knots.length+2*g.knots.length) (unloader g.run h.run) := by
  have hc := compiles_seq (compiles_seq (compiles_shearY ha hb h.neg)
    (compiles_affine α Affine.swap)) (compiles_shearY ha hb g.neg)
  have he : unloader g.run h.run = shearY g.neg.run ∘ (Affine.swap.run ∘ shearY h.neg.run) := by
    funext z; simp [unloader,shearY,Function.comp_def,sub_eq_add_neg]
  rw [he]; simpa using hc

/-- Cross all three maps algebraically on a single affine row; no limit or
derivative argument. The interval hypotheses are on the two actual inputs. -/
theorem loader_local_displacement (g h : ℝ → ℝ) (x y v κ η : ℝ)
    (hh : h (y+g x+v) = h (y+g x)+κ*v)
    (hg : g (x-κ*v) = g x-η*κ*v) :
    unloader g h ((loader g h (x,y)).1+v,(loader g h (x,y)).2) =
      (x-κ*v,y+(1+η*κ)*v) := by
  simp only [loader,unloader,hh]
  have e : x+h (y+g x) - (h (y+g x)+κ*v) = x-κ*v := by ring
  rw [e,hg]; apply Prod.ext <;> dsimp <;> ring

theorem loader_row_displacement (g h : ℝ → ℝ) (x y ε A κ η s : ℝ)
    (hs : 1+η*κ=s)
    (hh : h (ε*y+g x+ε*A) = h (ε*y+g x)+κ*(ε*A))
    (hg : g (x-κ*(ε*A)) = g x-η*κ*(ε*A)) :
    unloader g h ((loader g h (x,ε*y)).1+ε*A,(loader g h (x,ε*y)).2) =
      (x-κ*(ε*A), ε*(y+s*A)) := by
  rw [loader_local_displacement g h x (ε*y) (ε*A) κ η hh hg,hs]
  apply Prod.ext <;> dsimp <;> ring

/-- An affine law on an interval supplies the displacement identities used
above whenever both endpoints lie in that interval. -/
theorem local_increment {g : ℝ → ℝ} {J : Set ℝ} {a b x t : ℝ}
    (h : ∀ z ∈ J, g z = a*z+b) (hx : x∈J) (hx' : x+t∈J) :
    g (x+t) = g x + a*t := by rw [h _ hx',h _ hx]; ring

/-- Depth-independent zero on a return corridor: when a batch acts as the
identity at the loaded point, unloading is exactly the identity even at knots. -/
theorem exact_return {g h : ℝ → ℝ} {D : Point → Point} {z : Point}
    (hz : D (loader g h z) = loader g h z) :
    unloader g h (D (loader g h z)) = z := by rw [hz,unloader_loader]

end CW2
