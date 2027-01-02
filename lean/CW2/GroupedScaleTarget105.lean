import CW2.ScaleTarget
import CW2.GroupDepthChoice105
import CW2.GroupDepth105

noncomputable section
namespace CW2.Physical
open Dyadic

theorem matched_standard_error105 {f : ℝ→ℝ} (hf : InBall f) (L : ℕ) (hL : 9600≤L)
    (x : ℝ) (hx : x∈interval) :
    |(standardTarget f (GroupDepth.chooseScale105 L) (GroupDepth.chooseRows105 L-1)).run x-f x| ≤ (105156171:ℝ)/(L:ℝ)^4 := by
  let R := GroupDepth.chooseScale105 L
  let last := GroupDepth.chooseRows105 L-1
  have hn : last+1=GroupDepth.chooseRows105 L := by dsimp [last]; have := (GroupDepth.rows_bounds105 hL).1; omega
  have hn' : (last:ℝ)+1=(GroupDepth.chooseRows105 L:ℕ) := by exact_mod_cast hn
  have he := target_error hf R last (span R last) (span_pos R last) rfl x hx
  have hb := GroupDepth.budget_error105 hL (span_pos R last) (by rw [←hn']; exact span_lower R last)
  apply le_trans he
  convert hb using 1 <;> ring

theorem matched_standard_cost105 (L : ℕ) (hL : 9600≤L) :
    let R := GroupDepth.chooseScale105 L
    22*((GroupDepth.chooseRows105 L-1)+1)-20+780*2^R ≤ L := by
  dsimp only
  have hr := GroupDepth.rows_bounds105 hL
  omega
end CW2.Physical
