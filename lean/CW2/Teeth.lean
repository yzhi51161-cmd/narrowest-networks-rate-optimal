import CW2.Deposition

noncomputable section
namespace CW2

def tooth (c r x : ℝ) : ℝ := max (1-|x-c|/r) 0

def toothSpline (c r : ℝ) : HingeSum :=
  ⟨0,0,[(c-r,1/r),(c,-2/r),(c+r,1/r)]⟩

@[simp] theorem toothSpline_length (c r : ℝ) : (toothSpline c r).knots.length = 3 := rfl

theorem tooth_left {c r x : ℝ} (hr : 0 < r) (hx : x ≤ c-r) :
    tooth c r x = 0 := by
  rw [tooth,abs_of_nonpos (by linarith),max_eq_right]
  have h : 1 ≤ -(x-c)/r := (le_div_iff₀ hr).2 (by linarith)
  linarith

theorem tooth_right {c r x : ℝ} (hr : 0 < r) (hx : c+r ≤ x) :
    tooth c r x = 0 := by
  rw [tooth,abs_of_nonneg (by linarith),max_eq_right]
  have h : 1 ≤ (x-c)/r := (le_div_iff₀ hr).2 (by linarith)
  linarith

theorem toothSpline_run {r : ℝ} (hr : 0 < r) (c x : ℝ) :
    (toothSpline c r).run x = tooth c r x := by
  simp only [toothSpline,HingeSum.run,hingeTerms,zero_mul,zero_add,add_zero]
  by_cases hl : x ≤ c-r
  · rw [tooth_left hr hl,max_eq_right (by linarith : x-(c-r) ≤ 0),
      max_eq_right (by linarith : x-c ≤ 0),max_eq_right (by linarith : x-(c+r) ≤ 0)]
    ring
  by_cases hh : c+r ≤ x
  · rw [tooth_right hr hh,max_eq_left (by linarith : 0 ≤ x-(c-r)),
      max_eq_left (by linarith : 0 ≤ x-c),max_eq_left (by linarith : 0 ≤ x-(c+r))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ x-(c-r)),
      max_eq_right (by linarith : x-(c+r) ≤ 0)]
  rcases le_total x c with hc | hc
  · have hb : -(x-c)/r ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
    rw [max_eq_right (by linarith : x-c ≤ 0),tooth,abs_of_nonpos (by linarith),
      max_eq_left (by linarith)]
    field_simp; ring
  · have hb : (x-c)/r ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
    rw [max_eq_left (by linarith : 0 ≤ x-c),tooth,abs_of_nonneg (by linarith),
      max_eq_left (by linarith)]
    field_simp; ring

/-- Start of block i. -/
def edge (a : ℝ) (i : ℕ) : ℝ := 4*a*(i:ℝ)

@[simp] theorem edge_succ (a : ℝ) (i : ℕ) : edge a (i+1) = edge a i+4*a := by
  simp [edge,Nat.cast_add]; ring

theorem edge_mono {a : ℝ} (ha : 0 ≤ a) {i j : ℕ} (h : i ≤ j) : edge a i ≤ edge a j := by
  unfold edge; gcongr <;> exact_mod_cast h

/-- m copies of one tooth; the empty sum has no knots. -/
def teeth (a off r : ℝ) : ℕ → HingeSum
  | 0 => ⟨0,0,[]⟩
  | m+1 => (teeth a off r m).plus (toothSpline (edge a m+off) r)

@[simp] theorem teeth_knots (a off r : ℝ) (m : ℕ) : (teeth a off r m).knots.length = 3*m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [teeth,ih,Nat.mul_add]

theorem teeth_zero_of_all (a off r : ℝ) (hr : 0 < r) (m : ℕ) (x : ℝ)
    (h : ∀ i<m, tooth (edge a i+off) r x = 0) : (teeth a off r m).run x = 0 := by
  induction m with
  | zero => simp [teeth,HingeSum.run,hingeTerms]
  | succ n ih =>
    simp only [teeth,HingeSum.run_plus,toothSpline_run hr]
    rw [ih (fun i hi => h i (by omega)),h n (by omega),add_zero]

theorem teeth_one_of_others (a off r : ℝ) (hr : 0 < r) (m j : ℕ) (x : ℝ) (hj : j<m)
    (h : ∀ i<m, i ≠ j → tooth (edge a i+off) r x = 0) :
    (teeth a off r m).run x = tooth (edge a j+off) r x := by
  induction m with
  | zero => omega
  | succ n ih =>
    simp only [teeth,HingeSum.run_plus,toothSpline_run hr]
    by_cases hn : j=n
    · subst j; rw [teeth_zero_of_all a off r hr n x (fun i hi => h i (by omega) (by omega)),zero_add]
    · rw [ih (by omega) (fun i hi hne => h i (by omega) hne),h n (by omega) (Ne.symm hn),add_zero]

/-- Guard at every block boundary, including the outside boundaries and
excursions outside the entire row. The reader need not have a local sign. -/
theorem teeth_guard {a off γ p v : ℝ} (m j : ℕ) (hg : 0 < γ) (hga : γ < a)
    (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : |p-edge a j| ≤ γ/2) (hv : |v| ≤ a/2+γ/4) :
    (teeth a off (a-γ) m).run (p+v) = 0 := by
  have ha : 0 ≤ a := by linarith
  apply teeth_zero_of_all _ _ _ (by linarith)
  intro i hi
  obtain ⟨hp1,hp2⟩ := abs_le.mp hp
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  by_cases h : i < j
  · have he := edge_mono ha (show i+1 ≤ j by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith); linarith
  · have he := edge_mono ha (show j ≤ i by omega)
    apply tooth_left (by linarith); linarith

/-- Other blocks contribute zero inside a designated closed block, even
after a displacement within the certified range. -/
theorem teeth_on_block {a off γ p v : ℝ} (m j : ℕ) (hj : j<m) (hg : 0 < γ) (hga : γ < a)
    (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : edge a j ≤ p) (hp' : p ≤ edge a (j+1)) (hv : |v| ≤ a/2+γ/4) :
    (teeth a off (a-γ) m).run (p+v) = tooth (edge a j+off) (a-γ) (p+v) := by
  have ha : 0 ≤ a := by linarith
  apply teeth_one_of_others _ _ _ (by linarith) _ _ _ hj
  intro i hi hne
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  rcases lt_or_gt_of_ne hne with h | h
  · have he := edge_mono ha (show i+1 ≤ j by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith); linarith
  · have he := edge_mono ha (show j+1 ≤ i by omega)
    apply tooth_left (by linarith); linarith

end CW2
