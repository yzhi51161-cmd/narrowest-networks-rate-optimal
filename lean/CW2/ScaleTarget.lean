import CW2.PhysicalTarget
import CW2.DepthChoice

noncomputable section
namespace CW2.Physical
open Dyadic

def span (R last : ℕ) : ℝ := startX (4*2^R) last+4*2^R
def standardTarget (f : ℝ→ℝ) (R last : ℕ) := target f (span R last) R last

theorem span_formula (R last : ℕ) : span R last = ((last:ℝ)+1)*(4*(2:ℝ)^R+1)-1 := by
  unfold span startX; ring

theorem span_lower (R last : ℕ) : 4*((last:ℝ)+1)*(2:ℝ)^R≤span R last := by
  rw [span_formula]; nlinarith [show 0≤(last:ℝ) by positivity]

theorem span_pos (R last : ℕ) : 0<span R last := lt_of_lt_of_le (by positivity) (span_lower R last)

theorem standard_error {f : ℝ→ℝ} (hf : InBall f) (L : ℕ) (hL : 25000≤L)
    (x : ℝ) (hx : x∈interval) :
    |(standardTarget f (Depth.chooseScale L) (Depth.chooseRows L-1)).run x-f x| ≤ (862244669:ℝ)/(L:ℝ)^4 := by
  let R := Depth.chooseScale L
  let last := Depth.chooseRows L-1
  have hn : last+1=Depth.chooseRows L := by dsimp [last]; have := (Depth.rows_bounds hL).1; omega
  have hn' : (last:ℝ)+1=(Depth.chooseRows L:ℕ) := by exact_mod_cast hn
  have he := target_error hf R last (span R last) (span_pos R last) rfl x hx
  have hb := Depth.budget_error hL (span_pos R last) (by rw [←hn']; exact span_lower R last)
  apply le_trans he
  convert hb using 1 <;> ring

theorem standard_cost (L : ℕ) (hL : 25000≤L) :
    let R := Depth.chooseScale L
    12*((Depth.chooseRows L-1)+1)+Depth.scan (R+10) 0 R+52*2^R ≤ L := by
  dsimp only
  have hb := Depth.budget (Depth.chooseScale L+10) (Depth.chooseScale L) le_rfl
  have hr := Depth.rows_bounds hL
  omega
end CW2.Physical
