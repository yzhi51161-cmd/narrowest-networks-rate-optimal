import CW2.Polyline

noncomputable section

namespace CW2

/-- Positive dx and dq in the grid path. A core has dp = ±dx and a
return interval has dp = 0. The height at the start can be arbitrary. -/
structure Leg where
  dx : ℝ
  dq : ℝ
  dp : ℝ

def Leg.horizontal (l : Leg) : Segment := (l.dx,l.dq)
def Leg.phase (l : Leg) : Segment := (l.dq,l.dp-l.dx)

def xLen (l : List Leg) := (l.map Leg.dx).sum
def qLen (l : List Leg) := (l.map Leg.dq).sum
def pLen (l : List Leg) := (l.map Leg.dp).sum

@[simp] theorem horizontal_widths (l : List Leg) :
    widths (l.map Leg.horizontal) = xLen l := by
  induction l with
  | nil => simp [widths,xLen]
  | cons x xs ih => simp [widths,xLen,Leg.horizontal,ih,xLen] at *

@[simp] theorem horizontal_rises (l : List Leg) :
    rises (l.map Leg.horizontal) = qLen l := by
  induction l with
  | nil => simp [rises,qLen]
  | cons x xs ih => simp [rises,qLen,Leg.horizontal,ih,qLen] at *

@[simp] theorem phase_widths (l : List Leg) : widths (l.map Leg.phase) = qLen l := by
  induction l with
  | nil => simp [widths,qLen]
  | cons x xs ih => simp [widths,qLen,Leg.phase,ih,qLen] at *

@[simp] theorem phase_rises (l : List Leg) :
    rises (l.map Leg.phase) = pLen l - xLen l := by
  induction l with
  | nil => simp [rises,pLen,xLen]
  | cons x xs ih =>
    simp only [List.map_cons,rises,Leg.phase,ih,pLen,xLen,List.sum_cons]
    ring

def codeSpline (x₀ q₀ : ℝ) (l : List Leg) : HingeSum :=
  polyline x₀ q₀ (l.map Leg.horizontal)

def phaseSpline (x₀ q₀ p₀ : ℝ) (l : List Leg) : HingeSum :=
  polyline q₀ (p₀-x₀) (l.map Leg.phase)

@[simp] theorem codeSpline_knots (x₀ q₀ : ℝ) (l : List Leg) :
    (codeSpline x₀ q₀ l).knots.length = l.length+1 := by simp [codeSpline]

@[simp] theorem phaseSpline_knots (x₀ q₀ p₀ : ℝ) (l : List Leg) :
    (phaseSpline x₀ q₀ p₀ l).knots.length = l.length+1 := by simp [phaseSpline]

theorem codeSpline_on (x₀ q₀ x : ℝ) (pre : List Leg) (d : Leg) (post : List Leg)
    (hpos : ∀ z∈(pre++d::post), 0 < z.dx)
    (hx : x₀ + xLen pre ≤ x) (hx' : x ≤ x₀ + xLen pre + d.dx) :
    (codeSpline x₀ q₀ (pre++d::post)).run x =
      q₀ + qLen pre + (d.dq/d.dx)*(x-(x₀+xLen pre)) := by
  have hp : ∀ w∈(pre.map Leg.horizontal++d.horizontal::post.map Leg.horizontal), 0 < w.1 := by
    intro w hw
    have hw' : w ∈ (pre++d::post).map Leg.horizontal := by simpa using hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw'
    exact hpos _ hu
  simpa [codeSpline,Leg.horizontal,List.map_append] using
    polyline_on x₀ q₀ x (pre.map Leg.horizontal) d.horizontal (post.map Leg.horizontal)
      hp (by simpa using hx) (by simpa [Leg.horizontal] using hx')

theorem phaseSpline_on (x₀ q₀ p₀ q : ℝ) (pre : List Leg) (d : Leg) (post : List Leg)
    (hpos : ∀ z∈(pre++d::post), 0 < z.dq)
    (hq : q₀ + qLen pre ≤ q) (hq' : q ≤ q₀ + qLen pre + d.dq) :
    (phaseSpline x₀ q₀ p₀ (pre++d::post)).run q =
      (p₀-x₀) + (pLen pre-xLen pre) + ((d.dp-d.dx)/d.dq)*(q-(q₀+qLen pre)) := by
  have hp : ∀ w∈(pre.map Leg.phase++d.phase::post.map Leg.phase), 0 < w.1 := by
    intro w hw
    have hw' : w ∈ (pre++d::post).map Leg.phase := by simpa using hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw'
    exact hpos _ hu
  simpa [phaseSpline,Leg.phase,List.map_append] using
    polyline_on q₀ (p₀-x₀) q (pre.map Leg.phase) d.phase (post.map Leg.phase)
      hp (by simpa using hq) (by simpa [Leg.phase] using hq')

/-- With zero auxiliary input, the loader traces the designated path exactly
on every closed leg. In particular returns have constant phase, not a fast
sweep across the teeth. -/
theorem serpentine_on (x₀ q₀ p₀ t : ℝ) (pre : List Leg) (d : Leg) (post : List Leg)
    (hxp : ∀ z∈(pre++d::post), 0 < z.dx) (hqp : ∀ z∈(pre++d::post), 0 < z.dq)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    loader (codeSpline x₀ q₀ (pre++d::post)).run (phaseSpline x₀ q₀ p₀ (pre++d::post)).run
      (x₀+xLen pre+t*d.dx, 0) =
      (q₀+qLen pre+t*d.dq,p₀+pLen pre+t*d.dp) := by
  have hx : 0 < d.dx := hxp _ (by simp)
  have hq : 0 < d.dq := hqp _ (by simp)
  have g := codeSpline_on x₀ q₀ (x₀+xLen pre+t*d.dx) pre d post hxp
    (by nlinarith [mul_nonneg ht hx.le]) (by nlinarith [mul_nonneg (sub_nonneg.mpr ht') hx.le])
  have h := phaseSpline_on x₀ q₀ p₀ (q₀+qLen pre+t*d.dq) pre d post hqp
    (by nlinarith [mul_nonneg ht hq.le]) (by nlinarith [mul_nonneg (sub_nonneg.mpr ht') hq.le])
  have gg : (codeSpline x₀ q₀ (pre++d::post)).run (x₀+xLen pre+t*d.dx) = q₀+qLen pre+t*d.dq := by
    rw [g]; field_simp; ring
  simp only [loader,zero_add,gg,h]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem row_orientation_factor {d : Leg} (hx : d.dx ≠ 0) (hq : d.dq ≠ 0) :
    1 + (d.dq/d.dx)*((d.dp-d.dx)/d.dq) = d.dp/d.dx := by
  field_simp; ring

/-- One loader (and likewise its inverse) takes at most four layers per
leg plus four endpoint layers, independently of slopes and of the requested numerical precision. -/
theorem compiles_serpentine {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (x₀ q₀ p₀ : ℝ) (l : List Leg) :
    Compiles α (4*l.length+4) (loader (codeSpline x₀ q₀ l).run (phaseSpline x₀ q₀ p₀ l).run) := by
  have hc := compiles_loader ha hb (codeSpline x₀ q₀ l) (phaseSpline x₀ q₀ p₀ l)
  simp only [codeSpline_knots,phaseSpline_knots] at hc
  convert hc using 1 <;> omega

theorem compiles_unserpentine {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (x₀ q₀ p₀ : ℝ) (l : List Leg) :
    Compiles α (4*l.length+4) (unloader (codeSpline x₀ q₀ l).run (phaseSpline x₀ q₀ p₀ l).run) := by
  have hc := compiles_unloader ha hb (codeSpline x₀ q₀ l) (phaseSpline x₀ q₀ p₀ l)
  simp only [codeSpline_knots,phaseSpline_knots] at hc
  convert hc using 1 <;> omega

end CW2
