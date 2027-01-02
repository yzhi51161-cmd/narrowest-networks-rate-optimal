import CW3.FinalCells
import CW3.RowCode
import CW3.LowNet

noncomputable section
namespace CW3
open CW4 Set

/-- Compile a scalar program on the unit interval into the original network model. -/
theorem realize {D : ℕ} {F : ℝ → ℝ} (hF : Compiles D (fun x : V 1 => vec1 (F (x 0)))) :
    ∃ N : Net 0 1 1, ExactWidth 3 N ∧ N.depth ≤ D ∧
      ∀ t ∈ seg, N.eval (vec1 t) 0 = F t := by
  have hc : Continuous vec1 := continuous_pi (fun _ => continuous_id)
  obtain ⟨N,hW,hD,hN⟩ := hF (vec1 '' seg) (isCompact_Icc.image hc)
  refine ⟨N,hW,hD,?_⟩
  intro t ht
  have h := congrFun (hN (Set.mem_image_of_mem vec1 ht)) (0:Fin 1)
  exact h

theorem large_explicit {f : ℝ → ℝ} (hf : UnitC2 f) {n m : ℕ} (hn : 60 ≤ n) (hm : 30 ≤ m) :
    ∃ N : Net 0 1 1, ExactWidth 3 N ∧ N.depth ≤ 6*n+12*m ∧
      ∀ x ∈ seg, |N.eval (vec1 x) 0 - f x| ≤ Approx.eta (n*m)/2 := by
  classical
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have H : ∀ j : ℕ, j < n → ∃ w : List DM.Event,
      w.map Prod.snd = DM.rowOps m ∧
        ∀ u : ℝ, DM.signal (Front.phase j u) ((m:ℝ)*Approx.step (n*m)) w =
          Approx.row f n m j u - Approx.lin u (Approx.coarse f n m j) (Approx.coarse f n m (j+1)) := by
    intro j hj
    simpa only [Front.phase] using DM.choose_physical_row hf hn0 hm0 hj
  let words : ℕ → List DM.Event := fun j => if hj : j < n then Classical.choose (H j hj) else []
  have hop (j : ℕ) (hj : j < n) : (words j).map Prod.snd = DM.rowOps m := by
    simpa only [words,dif_pos hj] using (Classical.choose_spec (H j hj)).1
  have hsig (j : ℕ) (hj : j < n) (u : ℝ) :
      DM.signal (Front.phase j u) ((m:ℝ)*Approx.step (n*m)) (words j) =
        Approx.row f n m j u - Approx.lin u (Approx.coarse f n m j) (Approx.coarse f n m (j+1)) := by
    simpa only [words,dif_pos hj] using (Classical.choose_spec (H j hj)).2 u
  obtain ⟨ht,hgap,hb,_⟩ := Front.numeric hf (by omega : 46 ≤ n) (by omega : 2 ≤ m)
  have hC := Pipeline.compiles_value n ((m:ℝ)*Approx.step (n*m)) (Approx.gain n)
      (Approx.eps n m) (Approx.eps n m) (Approx.coarse f n m)
      (fun j => DM.pack ((words j).map Prod.fst)) (DM.rowOps m)
      hn0 ht hgap ht hb
  obtain ⟨N,hW,hD,hN⟩ := realize (hC.mono (Pipeline.physical_budget hn0 (DM.rowOps_length m)))
  refine ⟨N,hW,hD,?_⟩
  intro x hx
  rw [hN x hx]
  exact Finish.value_error hf hn hm words hop hsig hx

/-- The exact-width-three, all-depth, explicit ReLU approximation theorem.
Net, ExactWidth, UnitC2, and the scalar input/output convention are from CW4.Basic. -/
theorem main_explicit (f : ℝ → ℝ) (hf : UnitC2 f) (L : ℕ) (hL : 1 ≤ L) :
    ∃ N : Net 0 1 1, ExactWidth 3 N ∧ N.depth ≤ L ∧
      ∀ x ∈ seg, |N.eval (vec1 x) 0 - f x| ≤ (70000:ℝ)/(L:ℝ)^4 := by
  by_cases h : 720 ≤ L
  · obtain ⟨hn,hm,hD,ha,hb⟩ := Finish.allocation L h
    obtain ⟨N,hW,hN,he⟩ := large_explicit hf hn hm
    exact ⟨N,hW,hN.trans hD, fun x hx =>
      (he x hx).trans (Finish.highRate (by omega) (by omega) (by omega) ha hb)⟩
  · obtain ⟨N,hW,hD,hN⟩ := realize (compiles_low f L)
    refine ⟨N,hW,hD,fun x hx => ?_⟩
    rw [hN x hx]
    exact (Approx.plain_error hf L hx).trans (Approx.plain_budget hL (by omega))

#print axioms CW3.main_explicit
end CW3
