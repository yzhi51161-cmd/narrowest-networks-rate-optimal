import CWL.WarrenStrict
import CWL.WarrenAnalytic
import CWL.WarrenGradient
import CWL.WarrenAlgebra

noncomputable section
open MvPolynomial
namespace CWL

/-- The actual coarse bound obtained by the diagonal leading-power construction.
Here the degenerate cases (no tests, zero degree, or no variables) need no exclusions. -/
theorem signSet_card_le {P I : Type} [Fintype P] [Fintype I] (D : ℕ)
    (q : I → MvPolynomial P ℝ) (hd : ∀ i, (q i).totalDegree ≤ D) :
    (signSet q).card ≤ (2 * (Fintype.card I * D) + 3) ^ Fintype.card P := by
  classical
  obtain ⟨a, w, _, hnz, hs⟩ := strict_sign_representatives q
  let g := fun i => q i + C a
  have hg (i : I) : (g i).totalDegree ≤ D :=
    (totalDegree_add ..).trans (max_le (hd i) (by simp))
  have hi : Function.Injective (fun s => signs g (w s)) := by
    intro s t h
    exact Subtype.ext (by simpa only [g, hs] using h)
  let e := Fintype.card I * D + 2
  obtain ⟨R, δ, z, hδ, hz, hc⟩ := warren_critical g w hnz hi e
  have hb : (warrenBarrier g R).totalDegree < 2*e-1 := by
    have h := warren_barrier_degree g D hg R
    change (warrenBarrier g R).totalDegree ≤ 2*(Fintype.card I * D)+2 at h
    dsimp [e]
    omega
  obtain ⟨r, hr, hrel⟩ := warren_gradient_of_degree (warrenBarrier g R) e hb δ hδ
  have hc' := card_le_of_pure_relations (2*e-1) z hz r hr (fun s => hrel (z s) (hc s))
  have he : 2*e-1 = 2*(Fintype.card I * D)+3 := by dsimp [e]; omega
  simpa only [Fintype.card_coe, he] using hc'

/-- The original project interface, with the explicit witness C = 5. -/
theorem warren : WarrenBound := by
  classical
  refine ⟨5, by decide, ?_⟩
  intro P I _ _ _ hI D hD q hq
  have h := signSet_card_le D q hq
  have hp : 0 < Fintype.card I * D := Nat.mul_pos hI hD
  have hbase : 2 * (Fintype.card I * D) + 3 ≤ 5 * Fintype.card I * D := by
    rw [Nat.mul_assoc]; omega
  have hpos : 0 < 5 * Fintype.card I * D := by positivity
  exact (h.trans (Nat.pow_le_pow_left hbase _)).trans
    (Nat.pow_le_pow_right hpos (by omega : Fintype.card P ≤ 5 * Fintype.card P))

#print axioms signSet_card_le
#print axioms warren
end CWL
