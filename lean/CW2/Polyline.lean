import CW2.Loader

noncomputable section

namespace CW2

/-- A segment is (horizontal length, vertical increment). No division by a
vanishing length is used in the interpolation theorem. -/
abbrev Segment := ℝ × ℝ

def widths : List Segment → ℝ
  | [] => 0
  | z::zs => z.1 + widths zs

def rises : List Segment → ℝ
  | [] => 0
  | z::zs => z.2 + rises zs

/-- Two hinges per segment allow horizontal extrapolation at the two ends.
Coincident knots may occur; no merging is necessary for the depth bound. -/
def segmentKnots (a : ℝ) : List Segment → List (ℝ × ℝ)
  | [] => []
  | z::zs => (a,z.2/z.1)::(a+z.1,-(z.2/z.1))::segmentKnots (a+z.1) zs

/-- Merge the exiting and entering hinges at every shared endpoint. -/
def jumpKnots (a old : ℝ) : List Segment → List (ℝ × ℝ)
  | [] => [(a,-old)]
  | z::zs => (a,z.2/z.1-old)::jumpKnots (a+z.1) (z.2/z.1) zs

theorem jumpKnots_length (a old : ℝ) (l : List Segment) :
    (jumpKnots a old l).length = l.length+1 := by
  induction l generalizing a old with
  | nil => rfl
  | cons z l ih => simp [jumpKnots,ih]

theorem jumpTerms (a old x : ℝ) (l : List Segment) :
    hingeTerms (jumpKnots a old l) x =
      hingeTerms (segmentKnots a l) x-old*max (x-a) 0 := by
  induction l generalizing a old with
  | nil => simp [jumpKnots,segmentKnots,hingeTerms]
  | cons z l ih =>
    simp only [jumpKnots,segmentKnots,hingeTerms,ih]; ring

def polyline (a b : ℝ) (l : List Segment) : HingeSum :=
  ⟨b,0,jumpKnots a 0 l⟩

theorem segmentKnots_length (a : ℝ) (l : List Segment) :
    (segmentKnots a l).length = 2*l.length := by
  induction l generalizing a with
  | nil => simp [segmentKnots]
  | cons z l ih => simp [segmentKnots,ih,Nat.mul_add]

@[simp] theorem polyline_length (a b : ℝ) (l : List Segment) :
    (polyline a b l).knots.length = l.length+1 := jumpKnots_length a 0 l

theorem widths_nonneg {l : List Segment} (hl : ∀ z∈l, 0 < z.1) : 0 ≤ widths l := by
  induction l with
  | nil => simp [widths]
  | cons z l ih =>
    have hz : 0 < z.1 := hl _ (by simp)
    have ht := ih (fun w hw => hl _ (List.mem_cons_of_mem z hw))
    simpa [widths] using add_nonneg hz.le ht

theorem segmentTerms_left (a x : ℝ) (l : List Segment) (hax : x ≤ a)
    (hl : ∀ z∈l, 0 < z.1) : hingeTerms (segmentKnots a l) x = 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons z l ih =>
    have hz := hl z (by simp)
    have ht : ∀ w∈l, 0 < w.1 := fun w hw => hl w (List.mem_cons_of_mem z hw)
    have h1 : x-a ≤ 0 := by linarith
    have h2 : x-(a+z.1) ≤ 0 := by linarith
    simp [segmentKnots,hingeTerms,max_eq_right h1,max_eq_right h2,ih (a+z.1) (by linarith) ht]

/-- Segment-local interpolation, including both endpoints, with no assumption
on the signs or sizes of the vertical increments. -/
theorem segmentTerms_on (a x : ℝ) (pre : List Segment) (z : Segment)
    (post : List Segment) (hl : ∀ w∈(pre++z::post), 0 < w.1)
    (hx : a+widths pre ≤ x) (hx' : x ≤ a+widths pre+z.1) :
    hingeTerms (segmentKnots a (pre++z::post)) x =
      rises pre+(z.2/z.1)*(x-(a+widths pre)) := by
  induction pre generalizing a with
  | nil =>
    have hz : 0 < z.1 := hl z (by simp)
    have ht : ∀ w∈post, 0 < w.1 := fun w hw => hl w (by simp [hw])
    simp only [widths,add_zero] at hx hx'
    have h1 : 0 ≤ x-a := by linarith
    have h2 : x-(a+z.1) ≤ 0 := by linarith
    simp [widths,rises,segmentKnots,hingeTerms,max_eq_left h1,max_eq_right h2,
      segmentTerms_left (a+z.1) x post hx' ht]
  | cons w pre ih =>
    have hw : 0 < w.1 := hl w (by simp)
    have ht : ∀ v∈(pre++z::post), 0 < v.1 := fun v hv =>
      hl v (List.mem_cons_of_mem w hv)
    have hp : 0 ≤ widths pre := widths_nonneg (fun v hv =>
      ht v (List.mem_append_left _ hv))
    have hlow : (a+w.1)+widths pre ≤ x := by simpa [widths,add_assoc] using hx
    have hhi : x ≤ (a+w.1)+widths pre+z.1 := by simpa [widths,add_assoc] using hx'
    have h1 : 0 ≤ x-a := by linarith
    have h2 : 0 ≤ x-(a+w.1) := by linarith
    simpa only [List.cons_append,segmentKnots,hingeTerms,max_eq_left h1,max_eq_left h2,
      ih _ ht hlow hhi,rises,widths] using (show
        (w.2/w.1)*(x-a)+(-(w.2/w.1)*(x-(a+w.1))+
          (rises pre+(z.2/z.1)*(x-(a+w.1+widths pre)))) =
        w.2+rises pre+(z.2/z.1)*(x-(a+(w.1+widths pre))) by
          have hcancel : (w.2/w.1)*w.1 = w.2 := div_mul_cancel₀ _ hw.ne'
          linear_combination hcancel)

theorem polyline_on (a b x : ℝ) (pre : List Segment) (z : Segment)
    (post : List Segment) (hl : ∀ w∈(pre++z::post), 0 < w.1)
    (hx : a+widths pre ≤ x) (hx' : x ≤ a+widths pre+z.1) :
    (polyline a b (pre++z::post)).run x =
      b+rises pre+(z.2/z.1)*(x-(a+widths pre)) := by
  simp only [polyline,HingeSum.run,jumpTerms,zero_mul,sub_zero,add_zero,segmentTerms_on a x pre z post hl hx hx']
  ring

def slopeBudget (h : HingeSum) : ℝ := |h.slope|+(h.knots.map fun k => |k.2|).sum

theorem positivePart_nonexpansive (x y : ℝ) : |max x 0-max y 0| ≤ |x-y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp [max_eq_left hx,max_eq_left hy]
  · rw [max_eq_left hx,max_eq_right hy,sub_zero,abs_of_nonneg hx,abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_right hx,max_eq_left hy,zero_sub,abs_neg,abs_of_nonneg hy,abs_of_nonpos (by linarith)]; linarith
  · simp [max_eq_right hx,max_eq_right hy]

theorem hingeTerms_lipschitz (l : List (ℝ × ℝ)) (x y : ℝ) :
    |hingeTerms l x-hingeTerms l y| ≤ (l.map fun z => |z.2|).sum*|x-y| := by
  induction l with
  | nil => simp [hingeTerms]
  | cons z l ih =>
    rcases z with ⟨t,k⟩
    have hp := positivePart_nonexpansive (x-t) (y-t)
    rw [sub_sub_sub_cancel_right] at hp
    calc
      _ = |k*(max (x-t) 0-max (y-t) 0) + (hingeTerms l x-hingeTerms l y)| := by
        congr 1; dsimp [hingeTerms]; ring
      _ ≤ |k*(max (x-t) 0-max (y-t) 0)|+|hingeTerms l x-hingeTerms l y| := abs_add_le _ _
      _ ≤ |k| * |x-y| + (l.map fun z => |z.2|).sum*|x-y| := by
        rw [abs_mul]; gcongr
      _ = _ := by simp [add_mul]

theorem HingeSum.lipschitz_est (h : HingeSum) (x y : ℝ) :
    |h.run x-h.run y| ≤ slopeBudget h*|x-y| := by
  calc
    _ = |h.slope*(x-y)+(hingeTerms h.knots x-hingeTerms h.knots y)| := by
      congr 1; dsimp [HingeSum.run]; ring
    _ ≤ |h.slope*(x-y)|+|hingeTerms h.knots x-hingeTerms h.knots y| := abs_add_le _ _
    _ ≤ |h.slope| * |x-y|+(h.knots.map fun z => |z.2|).sum*|x-y| := by
      rw [abs_mul]; exact add_le_add_left (hingeTerms_lipschitz h.knots x y) _
    _ = _ := by simp [slopeBudget,add_mul]

end CW2
