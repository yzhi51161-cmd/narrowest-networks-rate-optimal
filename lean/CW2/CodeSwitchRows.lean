import CW2.CodeSwitch

noncomputable section
namespace CW2.CodeSwitch

def anchor (Q : ℕ→ℝ) (d : ℝ) (i : ℕ) : ℝ := Q i+d*(i:ℝ)

def lengthAt (α : ℝ) (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (d : ℝ) (i g : ℕ) : ℝ :=
  (anchor Q d (i+1)-anchor Q d i-(C g (i+1)-C g i))/(1-α)

def gapAt (α d0 d : ℝ) (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (i : ℕ) : Gap :=
  ⟨anchor Q d i+d0/4,lengthAt α Q C d i⟩

def bank (α d0 d : ℝ) (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) : ℕ→List Gap
  | 0 => []
  | i+1 => bank α d0 d Q C i ++ [gapAt α d0 d Q C i]

@[simp] theorem bank_length (α d0 d : ℝ) (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (m : ℕ) :
    (bank α d0 d Q C m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [bank,ih]

theorem bank_mem {α d0 d : ℝ} {Q : ℕ→ℝ} {C : ℕ→ℕ→ℝ} {m : ℕ} {v : Gap}
    (hv : v∈bank α d0 d Q C m) : ∃ i< m, v=gapAt α d0 d Q C i := by
  induction m with
  | zero => simp [bank] at hv
  | succ m ih =>
    simp only [bank,List.mem_append,List.mem_singleton] at hv
    rcases hv with hv|hv
    · obtain ⟨i,hi,he⟩ := ih hv; exact ⟨i,by omega,he⟩
    · exact ⟨m,by omega,hv⟩

theorem anchor_step {Q : ℕ→ℝ} {m : ℕ} {d0 d : ℝ} (hd : 0≤ d)
    (hQ : ∀ i< m,d0≤ Q (i+1)-Q i) {i : ℕ} (hi : i< m) :
    d0≤ anchor Q d (i+1)-anchor Q d i := by
  unfold anchor; rw [Nat.cast_add,Nat.cast_one]; linarith [hQ i hi]

theorem anchor_mono {Q : ℕ→ℝ} {m : ℕ} {d0 d : ℝ} (hd0 : 0≤ d0) (hd : 0≤ d)
    (hQ : ∀ i< m,d0≤ Q (i+1)-Q i) {i j : ℕ} (hij : i≤ j) (hj : j≤ m) :
    anchor Q d i≤ anchor Q d j := by
  induction j generalizing i with
  | zero =>
    have h : i=0 := by omega
    rw [h]
  | succ j ih =>
    by_cases e : i=j+1
    · subst i; exact le_rfl
    · have hh := ih (show i≤ j by omega) (by omega)
      have he := anchor_step hd hQ (show j< m by omega)
      linarith

theorem anchor_sep {Q : ℕ→ℝ} {m : ℕ} {d0 d : ℝ} (hd0 : 0≤ d0) (hd : 0≤ d)
    (hQ : ∀ i< m,d0≤ Q (i+1)-Q i) {i j : ℕ} (hij : i< j) (hj : j≤ m) :
    anchor Q d i+d0≤ anchor Q d j := by
  have he := anchor_step hd hQ (show i< m by omega)
  have hh := anchor_mono hd0 hd hQ (show i+1≤ j by omega) hj
  linarith

theorem lengthAt_bounds {α d0 : ℝ} (ha : 0< α) (hb : α<1) (hd0 : 0< d0)
    (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (m : ℕ)
    (hclose : ∀ g i, i≤ m → |C g i-Q i|≤ ((1-α)*d0/16)/4)
    (i g : ℕ) (hi : i< m) :
    0≤ lengthAt α Q C ((1-α)*d0/16) i g ∧
    lengthAt α Q C ((1-α)*d0/16) i g≤ d0/8 := by
  have hα : 0<1-α := by linarith
  obtain ⟨h1,h2⟩ := abs_le.mp (hclose g i (by omega))
  obtain ⟨h3,h4⟩ := abs_le.mp (hclose g (i+1) (by omega))
  unfold lengthAt anchor
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · apply div_nonneg _ hα.le
    nlinarith only [h1,h2,h3,h4,mul_pos hα hd0]
  · apply (div_le_iff₀ hα).2
    nlinarith only [h1,h2,h3,h4,mul_pos hα hd0]

theorem bank_good {α d0 : ℝ} (ha : 0< α) (hb : α<1) (hd0 : 0< d0)
    (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (m : ℕ)
    (hQ : ∀ i< m,d0≤ Q (i+1)-Q i)
    (hclose : ∀ g i, i≤ m → |C g i-Q i|≤ ((1-α)*d0/16)/4) :
    let d := (1-α)*d0/16
    let ls := bank α d0 d Q C m
    (∀ v∈ls,∀ g,0≤ v.len g) ∧ ls.Pairwise Gap.before := by
  dsimp only
  constructor
  · intro v hv g
    obtain ⟨i,hi,rfl⟩ := bank_mem hv
    exact (lengthAt_bounds ha hb hd0 Q C m hclose i g hi).1
  · induction m with
    | zero => simp [bank]
    | succ m ih =>
      rw [bank,List.pairwise_append]
      refine ⟨ih (fun i hi => hQ i (by omega)) (fun g i hi => hclose g i (by omega)),by simp,?_⟩
      intro v hv w hw
      simp only [List.mem_singleton] at hw; subst w
      obtain ⟨i,hi,rfl⟩ := bank_mem hv
      intro g
      have hlen := (lengthAt_bounds ha hb hd0 Q C (m+1) hclose i g (by omega)).2
      have hd : 0≤ (1-α)*d0/16 := div_nonneg (mul_nonneg (by linarith) hd0.le) (by norm_num)
      have hgap := anchor_sep hd0.le hd hQ hi (show m≤ m+1 by omega)
      dsimp [gapAt]; linarith

/-- The total compression from the first i gaps telescopes. -/
def lengths (α d : ℝ) (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (g : ℕ) : ℕ→ℝ
  | 0 => 0
  | i+1 => lengths α d Q C g i+lengthAt α Q C d i g

theorem lengths_telescope {α : ℝ} (hb : α<1) (d : ℝ) (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (g i : ℕ) :
    (1-α)*lengths α d Q C g i=anchor Q d i-anchor Q d 0-(C g i-C g 0) := by
  have hα : 1-α≠0 := by linarith
  induction i with
  | zero => simp [lengths]
  | succ i ih =>
    rw [lengths,mul_add,ih,lengthAt]
    field_simp [hα]; ring

theorem clips_append (u v : List Gap) (g : ℕ) (x : ℝ) : clips (u++v) g x=clips u g x+clips v g x := by
  simp [clips,List.map_append,List.sum_append]

/-- At a row reference tube, every earlier gap is saturated and every
later gap is zero. The sum is the explicit prefix compression. -/
theorem clips_bank_tube {α d0 : ℝ} (ha : 0< α) (hb : α<1) (hd0 : 0< d0)
    (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (m : ℕ)
    (hQ : ∀ i< m,d0≤ Q (i+1)-Q i)
    (hclose : ∀ g i, i≤ m → |C g i-Q i|≤ ((1-α)*d0/16)/4)
    (g i : ℕ) (hi : i≤ m) (v : ℝ) (hv : |v|≤ d0/8) (n : ℕ) (hn : n≤ m) :
    let d := (1-α)*d0/16
    clips (bank α d0 d Q C n) g (anchor Q d i+v)=lengths α d Q C g (min i n) := by
  dsimp only
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  have hd : 0≤ (1-α)*d0/16 := div_nonneg (mul_nonneg (by linarith) hd0.le) (by norm_num)
  induction n with
  | zero => simp [bank,lengths]
  | succ n ih =>
    rw [bank,clips_append,ih (by omega)]
    simp only [clips_cons,clips_nil,add_zero]
    have hlen := lengthAt_bounds ha hb hd0 Q C m hclose n g (by omega)
    by_cases hni : n< i
    · have hmin : min i n=n := min_eq_right hni.le
      have hmin' : min i (n+1)=n+1 := min_eq_right (by omega)
      rw [hmin,hmin',lengths]
      have hgap := anchor_sep hd0.le hd hQ hni hi
      have he : (gapAt α d0 ((1-α)*d0/16) Q C n).start +
          (gapAt α d0 ((1-α)*d0/16) Q C n).len g ≤ anchor Q ((1-α)*d0/16) i+v := by
        dsimp [gapAt]; linarith [hlen.2]
      dsimp only [gapAt] at he ⊢
      rw [clip_right hlen.1 he]
    · push_neg at hni
      rw [min_eq_left hni,min_eq_left (show i≤ n+1 by omega)]
      have hgap := anchor_mono hd0.le hd hQ hni (show n≤ m by omega)
      have he : anchor Q ((1-α)*d0/16) i+v ≤ (gapAt α d0 ((1-α)*d0/16) Q C n).start := by
        dsimp [gapAt]; linarith
      dsimp only [gapAt] at he ⊢
      rw [clip_left hlen.1 he,add_zero]

theorem reference_row_tube {α d0 : ℝ} (ha : 0< α) (hb : α<1) (hd0 : 0< d0)
    (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (m : ℕ)
    (hQ : ∀ i< m,d0≤ Q (i+1)-Q i)
    (hclose : ∀ g i, i≤ m → |C g i-Q i|≤ ((1-α)*d0/16)/4)
    (g i : ℕ) (hi : i≤ m) (v : ℝ) (hv : |v|≤ d0/8) :
    let d := (1-α)*d0/16
    reference α (C g 0-anchor Q d 0) (bank α d0 d Q C m) g (anchor Q d i+v)=C g i+v := by
  dsimp only
  have he := clips_bank_tube ha hb hd0 Q C m hQ hclose g i hi v hv m le_rfl
  dsimp only at he; rw [min_eq_left hi] at he
  rw [reference,he,lengths_telescope hb]; ring

/-- Actual networks for a complete cyclic address switch. The premise is
only separated address anchors and arbitrarily small data perturbations. -/
theorem cycle7_exists {α d0 : ℝ} (ha : 0< α) (hb : α<1) (hd0 : 0< d0)
    (Q : ℕ→ℝ) (C : ℕ→ℕ→ℝ) (m : ℕ)
    (hQ : ∀ i< m,d0≤ Q (i+1)-Q i)
    (hclose : ∀ g i, i≤ m → |C g i-Q i|≤ ((1-α)*d0/16)/4) :
    ∃ T : ℕ→ℝ→ℝ,
      (∀ g, Continuous (T g) ∧ Compiles α (2*m) (liftQ (T g))) ∧
      (∀ g i, i≤ m → ∀ v, |v|≤ d0/8 → T g (C g i+v)=C ((g+1)%7) i+v) ∧
      (∀ x, T 6 (T 5 (T 4 (T 3 (T 2 (T 1 (T 0 x))))))=x) := by
  let d := (1-α)*d0/16
  let ls := bank α d0 d Q C m
  let b := fun g => C g 0-anchor Q d 0
  obtain ⟨hp,hs⟩ := bank_good ha hb hd0 Q C m hQ hclose
  have hF : ∀ g, ∃ F : ℝ→ℝ, Continuous F ∧ Compiles α (2*m) (liftQ F) ∧
      ∀ x, F (reference α (b g) ls g x)=reference α (b ((g+1)%7)) ls ((g+1)%7) x := by
    intro g
    have he := transport_exists ha hb ls hp hs (b g) (b ((g+1)%7)) g ((g+1)%7)
    have hlen : ls.length=m := bank_length _ _ _ _ _ _
    simpa [hlen] using he
  choose T hTcont hTcomp hT using hF
  refine ⟨T,fun g => ⟨hTcont g,hTcomp g⟩,?_,?_⟩
  · intro g i hi v hv
    have he := hT g (anchor Q d i+v)
    have h1 := reference_row_tube ha hb hd0 Q C m hQ hclose g i hi v hv
    have h2 := reference_row_tube ha hb hd0 Q C m hQ hclose ((g+1)%7) i hi v hv
    change reference α (b g) ls g (anchor Q d i+v)=C g i+v at h1
    change reference α (b ((g+1)%7)) ls ((g+1)%7) (anchor Q d i+v)=C ((g+1)%7) i+v at h2
    rw [h1,h2] at he; exact he
  · intro x
    obtain ⟨u,rfl⟩ := (reference_mono_surj ha hb ls hp hs (b 0) 0).2.1 x
    have h0 := hT 0 u; have h1 := hT 1 u; have h2 := hT 2 u
    have h3 := hT 3 u; have h4 := hT 4 u; have h5 := hT 5 u; have h6 := hT 6 u
    norm_num at h0 h1 h2 h3 h4 h5 h6
    rw [h0,h1,h2,h3,h4,h5,h6]

end CW2.CodeSwitch
