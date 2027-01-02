import CW3.BitTable
import CW3.RowScale

noncomputable section
namespace CW3.DM

/-- The actual codes used by even and odd rows. No datum in the physical pulse list
depends on the row, its orientation, the samples, or the evaluation point. -/
theorem choose_phased {m j : ℕ} (hm : 0 < m) (a : ℕ → ℤ)
    (ha : ∀ i < m-1, -3 ≤ a i ∧ a i ≤ 3) :
    ∃ w : List Event, w.map Prod.snd = rowOps m ∧ ∀ u c,
      signal (if j%2=0 then u else 1-u) c w = -c*∑ r ∈ Finset.range (m-1),
        (a r:ℝ)*Approx.green m (r+1) u := by
  by_cases hj : j%2=0
  · obtain ⟨w,hw,hs⟩ := choose_controls m a ha
    refine ⟨w,hw,?_⟩
    intro u c; rw [if_pos hj,hs]; simp only [hat,Approx.green,Nat.cast_add,Nat.cast_one]
  · let ar := fun r => a ((m-1)-1-r)
    have har : ∀ r < m-1, -3 ≤ ar r ∧ ar r ≤ 3 := by
      intro r hr; apply ha; omega
    obtain ⟨w,hw,hs⟩ := choose_controls m ar har
    refine ⟨w,hw,?_⟩
    intro u c; rw [if_neg hj,hs]
    have h := Approx.green_sum_reflect hm (fun r => (a r:ℝ)) u
    unfold ar
    exact congrArg (fun z => -c*z) (by simpa only [hat,Approx.green,Nat.cast_add,Nat.cast_one] using h)

/-- A single row word delivers precisely the missing difference between the
true quantized spline and its boundary chord. -/
theorem choose_physical_row {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m j : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hj : j < n) :
    ∃ w : List Event, w.map Prod.snd = rowOps m ∧ ∀ u : ℝ,
      signal (if j%2=0 then u else 1-u) ((m:ℝ)*Approx.step (n*m)) w =
        Approx.row f n m j u -
          Approx.lin u (Approx.coarse f n m j) (Approx.coarse f n m (j+1)) := by
  obtain ⟨w,hw,hs⟩ := choose_phased (j:=j) hm (Approx.control f n m j)
    (fun _ hr => Approx.control_bounds hf hn hm hj hr)
  refine ⟨w,hw,?_⟩; intro u
  rw [hs,Approx.row_formula f hm]; ring

end CW3.DM
