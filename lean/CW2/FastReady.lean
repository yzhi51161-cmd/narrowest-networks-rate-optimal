import CW2.FastReadout
namespace CW2.FastReadout
open CW2.Readout
/-- An arbitrarily small slack in the fold estimate works simultaneously at all plane points. -/
theorem fold_ready {α : ℝ} (ha : 0 < α) (hb : α < 1) (ds : List Digit) (lam ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {θ u : ℝ}, 0 < θ → θ ≤ η → 0 < u →
      ∀ z : Plane, |(FastReadout.disp α θ lam ds u z).2| < |lam|+ε := by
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
  exact (disp_bound ha hb hθ hu lam ds z).2.trans_lt (by change A θ < _; linarith)

/-- A single strictly positive radius valid before choosing any loader slopes or tolerances.
The data may specify different words, capacities and centers at each finite table index. -/
theorem bank_ready {α : ℝ} (ha : 0 < α) (hb : α < 1) {ι : Type*} (bank : List ι) (w : ι → List Digit) (q s lam : ι → ℝ)
    (M ε : ℝ) (hM : 0 ≤ M) (he : 0 < ε)
    (hr : ∀ i ∈ bank, regular (w i) (q i))
    (hs : ∀ i ∈ bank, Readout.slope (w i) (q i)=s i) :
    ∃ η : ℝ, 0<η ∧ η≤1 ∧ ∀ i ∈ bank, ∀ {θ : ℝ}, 0<θ → θ≤η →
      let v := linearDisp α (lam i) (w i) (q i) θ
      |v.2-s i*lam i| < ε ∧
        ∀ {u : ℝ}, 0<u → u≤1 → ∀ a : Plane, |a.1-q i|≤η → |a.2|≤M →
            FastReadout.disp α θ (lam i) (w i) u a=v := by
  induction bank with
  | nil => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | cons i bank ih =>
    obtain ⟨r,hr0,hr1,hlocal⟩ := local_disp ha hb (lam i) (w i) (q i) M hM (hr i List.mem_cons_self)
    have hc : Continuous (fun θ => (linearDisp α (lam i) (w i) (q i) θ).2) :=
      (linearDisp_continuous α (lam i) (w i) (q i)).snd
    obtain ⟨t,ht,hc'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0)) ε he
    obtain ⟨r',hr'0,_,hbank⟩ := ih (fun j hj => hr j (List.mem_cons_of_mem _ hj))
                                  (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    let η := min (min r (t/2)) r'
    have hη : 0<η := lt_min (lt_min hr0 (by positivity)) hr'0
    have hηr : η≤r := (min_le_left _ _).trans (min_le_left _ _)
    have hηt : η≤t/2 := (min_le_left _ _).trans (min_le_right _ _)
    have hηr' : η≤r' := min_le_right _ _
    refine ⟨η,hη,hηr.trans hr1,?_⟩
    intro j hj θ hθ hθe
    rcases List.mem_cons.mp hj with eq | hj'
    · subst j
      constructor
      · have ht' : dist θ 0 < t := by rw [Real.dist_eq,sub_zero,abs_of_pos hθ]; linarith
        have hh := hc' ht'
        simpa [Real.dist_eq,linearDisp_zero,hs i List.mem_cons_self] using hh
      · intro u hu hu1 a ha hb
        exact hlocal a hθ (hθe.trans hηr) hu hu1 (ha.trans hηr) hb
    · have h := hbank j hj' hθ (hθe.trans hηr')
      refine ⟨h.1,?_⟩
      intro u hu hu1 a ha hb
      exact h.2 hu hu1 a (ha.trans hηr') hb


end CW2.FastReadout
