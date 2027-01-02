import CW2.Ready

namespace CW2.Readout

/-- Digit signs are data, not network parameters: a reader depends only on its list of bases. -/
theorem same_bases (w v : List Digit) (h : w.map Digit.base=v.map Digit.base) :
    gain w=gain v ∧ (∀ q, run w q=run v q) ∧
    (∀ q, regular w q ↔ regular v q) ∧ (∀ q, slope w q=slope v q) ∧
    (∀ lam q θ, linearDisp lam w q θ=linearDisp lam v q θ) ∧
    (∀ θ lam u z, disp θ lam w u z=disp θ lam v u z) ∧
    (∀ θ z, forward θ w z=forward θ v z) ∧ (∀ θ z, backward θ w z=backward θ v z) := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons b bs => simp at h
  | cons a as ih =>
    cases v with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨hg,ha,hr,hs,hl,hd,hf,hb⟩ := ih bs h.2
      have ht (x : ℝ) : tent a x=tent b x := by simp only [tent,h.1]
      have hstep (θ : ℝ) (z : Plane) : step θ a z=step θ b z := by simp only [step,ht]
      have hback (θ : ℝ) (z : Plane) : back θ a z=back θ b z := by simp only [back,ht]
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simp only [gain,h.1,hg]
      · intro q; simp only [run,ht,ha]
      · intro q; simp only [regular,ht,hr]
      · intro q; simp only [slope,ht,hs]
      · intro lam q θ; simp only [linearDisp,ht,h.1,hl]
      · intro θ lam u z; simp only [disp,h.1,hstep,hd]
      · intro θ z; simp only [forward,hstep,hf]
      · intro θ z; simp only [backward,hb,hback]

theorem regular_of_bases (w v : List Digit) (h : w.map Digit.base=v.map Digit.base) (q : ℝ) :
    regular w q ↔ regular v q := (same_bases w v h).2.2.1 q
theorem slope_of_bases (w v : List Digit) (h : w.map Digit.base=v.map Digit.base) (q : ℝ) :
    slope w q=slope v q := (same_bases w v h).2.2.2.1 q
theorem disp_of_bases (w v : List Digit) (h : w.map Digit.base=v.map Digit.base) (θ lam u : ℝ) (z : Plane) :
    disp θ lam w u z=disp θ lam v u z := (same_bases w v h).2.2.2.2.2.1 θ lam u z

/-- A single strictly positive radius valid before choosing any loader slopes or tolerances.
The data may specify different words, capacities and centers at each finite table index. -/
theorem bank_ready {ι : Type*} (bank : List ι) (w : ι → List Digit) (q s lam : ι → ℝ)
    (M ε : ℝ) (hM : 0 ≤ M) (he : 0 < ε)
    (hr : ∀ i ∈ bank, regular (w i) (q i))
    (hs : ∀ i ∈ bank, slope (w i) (q i)=s i) :
    ∃ η : ℝ, 0<η ∧ η≤1 ∧ ∀ i ∈ bank, ∀ {θ : ℝ}, 0<θ → θ≤η →
      let v := linearDisp (lam i) (w i) (q i) θ
      |v.2-s i*lam i| < ε ∧
        ∀ {u : ℝ}, 0<u → u≤1 → ∀ a : Plane, |a.1-q i|≤η → |a.2|≤M →
            disp θ (lam i) (w i) u a=v := by
  induction bank with
  | nil => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | cons i bank ih =>
    obtain ⟨r,hr0,hr1,hlocal⟩ := local_disp (lam i) (w i) (q i) M hM (hr i List.mem_cons_self)
    have hc : Continuous (fun θ => (linearDisp (lam i) (w i) (q i) θ).2) :=
      (linearDisp_continuous (lam i) (w i) (q i)).snd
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

end CW2.Readout
namespace CW2.Readout

theorem gain_prod (w : List Digit) : gain w=(w.map Digit.base).prod := by
  induction w with
  | nil => rfl
  | cons d ds ih => simp [gain,ih]

/-- One data-independent word for all rows and columns; K need not stop within the stored data. -/
theorem common_word_reads (s i K : ℕ) (before after : List Bool) (b : Bool)
    (hK : s+before.length+2 ≤ K) :
    let w := List.replicate K (fixed false)
    let q := code s i (before++b::after) + (3/2)/(8:ℝ)^(s+before.length)
    regular w q ∧ slope w q = -sign (fixed b) := by
  let pre := address s i++before.map fixed
  let n := s+before.length
  let l := List.replicate (K-(n+2)) (fixed false)
  let w' := pre++fixed b::fixed false::l
  have hp : pre.map Digit.base=List.replicate n (8:ℝ) := by
    simp only [pre,List.map_append,address_bases,data_bases,←List.replicate_add,n]
  have hg : gain pre=(8:ℝ)^n := by rw [gain_prod,hp,List.prod_replicate]
  have hnl : n+((K-(n+2))+1+1)=K := by dsimp [n] at *; omega
  have hb : w'.map Digit.base=(List.replicate K (fixed false)).map Digit.base := by
    change (pre++fixed b::fixed false::l).map Digit.base=_
    simp only [List.map_append,hp,List.map_cons,l,List.map_replicate,fixed]
    rw [←List.replicate_succ,←List.replicate_succ,←List.replicate_add,hnl]
  have h := code_reads s i before after b (fixed false) l
  change regular w' (code s i (before++b::after)+(3/2)/gain pre) ∧
    slope w' (code s i (before++b::after)+(3/2)/gain pre) = _ at h
  rw [hg] at h
  dsimp only
  exact ⟨(regular_of_bases _ _ hb _).mp h.1,(slope_of_bases _ _ hb _).symm.trans h.2⟩

end CW2.Readout
namespace CW2.Readout

theorem index_reads (s i K j : ℕ) (data : List Bool) (hj : j<data.length)
    (hK : s+j+2≤K) :
    let w := List.replicate K (fixed false)
    let q := code s i data + (3/2)/(8:ℝ)^(s+j)
    regular w q ∧ slope w q = -sign (fixed data[j]) := by
  have hlen := List.length_take_of_le (le_of_lt hj)
  have he : data.take j ++ data[j] :: data.drop (j+1) = data := by
    rw [←List.drop_eq_getElem_cons hj,List.take_append_drop]
  have h := common_word_reads s i K (data.take j) (data.drop (j+1)) data[j] (by simpa [hlen] using hK)
  simpa only [he,hlen] using h

end CW2.Readout
