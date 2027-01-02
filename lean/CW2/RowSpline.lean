import CW2.WaveletAtoms
import CW2.Interpolation
import Mathlib.Tactic.FunProp

noncomputable section
namespace CW2.Dyadic

def kink (t : ℝ) := max 0 t
def dd (v : ℕ → ℝ) (i : ℕ) := v (i+2) - 2*v (i+1) + v i
def coarse4 (v : ℕ → ℝ) (z : ℝ) :=
  v 0 + (v 1-v 0)*z + dd v 0 * kink (z-1) + dd v 1 * kink (z-2) + dd v 2 * kink (z-3)

theorem coarse4_cell (v : ℕ → ℝ) (i : ℕ) (hi : i < 4) {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    coarse4 v (i+t) = seg v i t := by
  interval_cases i <;> norm_num [coarse4,seg,dd,kink] <;>
    repeat' first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  all_goals ring

/-- One coarsest kink, at the midpoint, with affine continuation at both ends. -/
def coarse2 (v : ℕ→ℝ) (z : ℝ) := v 0+(v 1-v 0)*z+dd v 0*kink (z-1)

theorem coarse2_cell (v : ℕ→ℝ) (i : ℕ) (hi : i<2) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    coarse2 v (i+t)=seg v i t := by
  interval_cases i <;> norm_num [coarse2,seg,dd,kink] <;>
    repeat' first | rw [max_eq_left (by linarith)] | rw [max_eq_right (by linarith)]
  all_goals ring

def rowSpline (h : ℝ) : ℕ → ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0,r,v,z => coarse2 (coarsen v) (z/2)+
      planeSum 1 (fun k => quant (radius h r) (cL v k) (nbits r))
        (fun k => quant (radius h r) (cR v k) (nbits r)) z
  | R+1, r,v,z => rowSpline h R (r+1) (coarsen v) (z/2) +
      planeSum (2^(R+1)) (fun k => quant (radius h r) (cL v k) (nbits r))
        (fun k => quant (radius h r) (cR v k) (nbits r)) z

theorem rowSpline_cell (h : ℝ) (R r : ℕ) (v : ℕ → ℝ)
    {i : ℕ} (hi : i < 4*2^R) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    rowSpline h R r v (i+t) = quantSpline h R r v i t := by
  induction R generalizing r v i t with
  | zero =>
    have hi' : i<4 := by simpa using hi
    have hn : i/2<2 := by omega
    have hd : (i:ℝ)=2*((i/2:ℕ):ℝ)+(i%2:ℕ) := by exact_mod_cast (show i=2*(i/2)+i%2 by omega)
    have hu : ((i%2:ℕ):ℝ)≤1 := by exact_mod_cast (show i%2≤1 by omega)
    have hx : ((i:ℝ)+t)/2=((i/2:ℕ):ℝ)+(((i%2:ℕ):ℝ)/2+t/2) := by linarith
    rw [rowSpline,quantSpline,hx,coarse2_cell _ _ hn (by positivity) (by linarith),
      planeSum_cell (m:=1) (by simpa using hi') _ _ ht ht']
    ring
  | succ R ih =>
    have hn : i/2 < 4*2^R := by rw [pow_succ] at hi; omega
    have hu : ((i%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show i%2≤1 by omega)
    have hd : (i:ℝ) = 2*((i/2:ℕ):ℝ)+(i%2:ℕ) := by exact_mod_cast (show i = 2*(i/2)+i%2 by omega)
    have hx : ((i:ℝ)+t)/2 = ((i/2:ℕ):ℝ) + (((i%2:ℕ):ℝ)/2+t/2) := by linarith
    rw [rowSpline, quantSpline, hx, ih (r+1) (coarsen v) hn (by positivity) (by linarith),
      planeSum_cell hi _ _ ht ht']
    ring

@[fun_prop] theorem hat_continuous : Continuous hat := by unfold hat; fun_prop
@[fun_prop] theorem psiL_continuous : Continuous psiL := by unfold psiL; fun_prop
@[fun_prop] theorem psiR_continuous : Continuous psiR := by unfold psiR; fun_prop
@[fun_prop] theorem planeSum_continuous (m : ℕ) (u w : ℕ → ℝ) : Continuous (planeSum m u w) := by
  unfold planeSum; fun_prop
@[fun_prop] theorem coarse4_continuous (v : ℕ → ℝ) : Continuous (coarse4 v) := by
  unfold coarse4 kink; fun_prop
@[fun_prop] theorem coarse2_continuous (v : ℕ→ℝ) : Continuous (coarse2 v) := by
  unfold coarse2 kink; fun_prop
@[fun_prop] theorem rowSpline_continuous (h : ℝ) (R r : ℕ) (v : ℕ → ℝ) :
    Continuous (rowSpline h R r v) := by
  induction R generalizing r v with
  | zero =>
    change Continuous (fun z:ℝ => coarse2 (coarsen v) (z/2)+_)
    exact ((coarse2_continuous _).comp (by fun_prop : Continuous (fun z:ℝ => z/2))).add (planeSum_continuous _ _ _)
  | succ R ih =>
    change Continuous (fun z : ℝ => rowSpline h R (r+1) (coarsen v) (z/2) + _)
    exact ((ih _ _).comp (by fun_prop : Continuous (fun z : ℝ => z/2))).add (planeSum_continuous _ _ _)

end CW2.Dyadic
