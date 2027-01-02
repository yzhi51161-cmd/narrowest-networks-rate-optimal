import CW2.ScaleTarget
import CW2.GroupDepthChoice
import CW2.GroupDepthList

noncomputable section
namespace CW2.Physical
open Dyadic

theorem grouped_standard_error {f : ℝ→ℝ} (hf : InBall f) (L : ℕ) (hL : 11000≤L)
    (x : ℝ) (hx : x∈interval) :
    |(standardTarget f (GroupDepth.chooseScale L) (GroupDepth.chooseRows L-1)).run x-f x| ≤ (142866777:ℝ)/(L:ℝ)^4 := by
  let R := GroupDepth.chooseScale L
  let last := GroupDepth.chooseRows L-1
  have hn : last+1=GroupDepth.chooseRows L := by dsimp [last]; have := (GroupDepth.rows_bounds hL).1; omega
  have hn' : (last:ℝ)+1=(GroupDepth.chooseRows L:ℕ) := by exact_mod_cast hn
  have he := target_error hf R last (span R last) (span_pos R last) rfl x hx
  have hb := GroupDepth.budget_error hL (span_pos R last) (by rw [←hn']; exact span_lower R last)
  apply le_trans he
  convert hb using 1 <;> ring

theorem grouped_standard_cost (L : ℕ) (hL : 11000≤L) :
    let R := GroupDepth.chooseScale L
    26*((GroupDepth.chooseRows L-1)+1)+764*2^R ≤ L := by
  dsimp only
  have hr := GroupDepth.rows_bounds hL
  omega
end CW2.Physical
