import CW2.Codebook
import CW2.Cylinder

namespace CW2.Readout

/-- Data suffix length and unused suffix bits do not affect the decoded orientation. -/
theorem code_reads (s i : ℕ) (before after : List Bool) (b : Bool) (e : Digit) (ds : List Digit) :
    let pre := address s i ++ before.map fixed
    let q := code s i (before++b::after) + (3/2)/gain pre
    regular (pre++fixed b::e::ds) q ∧ slope (pre++fixed b::e::ds) q = -sign (fixed b) := by
  dsimp only
  rw [code_at_bit]
  have ht : |pack (after.map fixed) 0| ≤ (3:ℝ)/2 := pack_bounded _ (by norm_num) (by norm_num)
  exact ⟨regular_mark _ (fixed b) e ds ht, slope_mark _ (fixed b) e ds ht⟩



/-- A single tolerance and row radius, for every bounded second coordinate on this row. -/
theorem row_ready (pre : List Digit) (d e : Digit) (ds : List Digit) {z : ℝ}
    (hz : |z| ≤ (3:ℝ)/2) (lam M ε : ℝ) (hM : 0 ≤ M) (he : 0 < ε) :
    let w := pre++d::e::ds
    let q := pack pre (sign d+z/d.base) + (3/2)/gain pre
    ∃ η : ℝ, 0 < η ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ η →
      ∃ v : Plane, |v.2 - (-sign d*lam)| < ε ∧
        ∀ a : Plane, |a.1-q|≤η → |a.2|≤M → disp θ lam w 1 a=v := by
  dsimp only
  let w := pre++d::e::ds
  let q := pack pre (sign d+z/d.base)+(3/2)/gain pre
  have hreg : regular w q := regular_mark pre d e ds hz
  obtain ⟨r,hr,_,hl⟩ := local_disp lam w q M hM hreg
  have hc : Continuous (fun θ => (linearDisp lam w q θ).2) := (linearDisp_continuous lam w q).snd
  obtain ⟨t,ht,hc'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) ε he
  have hsg : slope w q = -sign d := slope_mark pre d e ds hz
  refine ⟨min r (t/2),lt_min hr (by positivity),?_⟩
  intro θ hθ hη
  have hθr := hη.trans (min_le_left _ _)
  have hθt := hη.trans (min_le_right _ _)
  refine ⟨linearDisp lam w q θ,?_,?_⟩
  · have ht' : dist θ 0 < t := by rw [Real.dist_eq,sub_zero,abs_of_pos hθ]; linarith
    have h := hc' ht'
    simpa [Real.dist_eq,linearDisp_zero,hsg] using h
  · intro a ha hb
    exact hl a hθ hθr zero_lt_one le_rfl (ha.trans (min_le_left _ _)) hb

/-- An arbitrarily small slack in the fold estimate works simultaneously at all plane points. -/
theorem fold_ready (ds : List Digit) (lam ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {θ u : ℝ}, 0 < θ → θ ≤ η → 0 < u →
      ∀ z : Plane, |(disp θ lam ds u z).2| < |lam|+ε := by
  let A := fun θ : ℝ => (1+θ)^ds.length*|lam|
  have hc : Continuous A := by dsimp only [A]; fun_prop
  obtain ⟨t,ht,hc'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) ε he
  refine ⟨t/2,by positivity,?_⟩
  intro θ u hθ hη hu z
  have ht' : dist θ 0 < t := by rw [Real.dist_eq,sub_zero,abs_of_pos hθ]; linarith
  have h := hc' ht'
  rw [Real.dist_eq,abs_lt] at h
  have h0 : A 0 = |lam| := by simp [A]
  rw [h0] at h
  exact (disp_bound hθ hu lam ds z).2.trans_lt (by change A θ < _; linarith)

/-- A finite bank of independently established positive open radii has a common choice. -/
theorem common_radius {ι : Type*} (l : List ι) (Q : ι → ℝ → Prop)
    (h : ∀ i ∈ l, ∃ r : ℝ, 0 < r ∧ ∀ t, 0 < t → t ≤ r → Q i t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, 0 < t → t ≤ r → ∀ i ∈ l, Q i t := by
  induction l with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons i l ih =>
    obtain ⟨r,hr,hi⟩ := h i (List.mem_cons_self)
    obtain ⟨s,hs,hl⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨min r s,lt_min hr hs,?_⟩
    intro t ht hm j hj
    rcases List.mem_cons.mp hj with e | e
    · subst j; exact hi t ht (hm.trans (min_le_left _ _))
    · exact hl t ht (hm.trans (min_le_right _ _)) j e

end CW2.Readout
