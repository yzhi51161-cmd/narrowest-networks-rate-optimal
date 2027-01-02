import CWL.IncomingGeometry

noncomputable section
open CW4 MvPolynomial
namespace CWL.Geometry
variable {σ : Type*} {m : ℕ}
variable {old : Fin m → PWire σ} {rows : Fin 2 → PRow σ}
variable {ends : Fin 2 → HomPoint σ} {u : σ→ℝ}

def affineOnPair (a b t : ℝ) := (1-t)*a+t*b

theorem affineOnPair_mono {a b : ℝ} (h : a≤b) : Monotone (affineOnPair a b) := by
  intro r s hrs
  unfold affineOnPair
  nlinarith only [mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr h)]

theorem affineOnPair_anti {a b : ℝ} (h : b≤a) : Antitone (affineOnPair a b) := by
  intro r s hrs
  unfold affineOnPair
  nlinarith only [mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr h)]

def Opposite (a b : ℝ) : Prop := (a<0 ∧ 0<b) ∨ (0<a ∧ b<0)

theorem opposite_endpoints {a b r s : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : Opposite (affineOnPair a b r) (affineOnPair a b s)) :
    Opposite a b := by
  have hp : ∃ t ∈ Set.Icc (0:ℝ) 1, 0 < affineOnPair a b t := by
    rcases h with h|h
    · exact ⟨s,hs,h.2⟩
    · exact ⟨r,hr,h.1⟩
  have hn : ∃ t ∈ Set.Icc (0:ℝ) 1, affineOnPair a b t < 0 := by
    rcases h with h|h
    · exact ⟨r,hr,h.1⟩
    · exact ⟨s,hs,h.2⟩
  obtain ⟨p,hp,hpos⟩ := hp
  obtain ⟨q,hq,hneg⟩ := hn
  by_cases ha : a<0
  · left; refine ⟨ha,?_⟩
    by_contra! hb
    have hmono := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) ha.le)
      (mul_nonpos_of_nonneg_of_nonpos hp.1 hb)
    exact not_lt_of_ge hmono hpos
  · right
    have ha' := le_of_not_gt ha
    have hb : b<0 := by
      by_contra! hb
      have hmono := add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) ha') (mul_nonneg hq.1 hb)
      exact not_lt_of_ge hmono hneg
    refine ⟨?_,hb⟩
    by_contra! ha''
    have hmono := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) ha'')
      (mul_nonpos_of_nonneg_of_nonpos hp.1 hb.le)
    exact not_lt_of_ge hmono hpos

theorem between_opposite_root {a b r s z : ℝ} (hrs : r≤s)
    (hcross : Opposite (affineOnPair a b r) (affineOnPair a b s))
    (hz : affineOnPair a b z=0) : r<z ∧ z<s := by
  rcases hcross with h|h
  · have hab : a≤b := by
      by_contra! hb
      have hh := affineOnPair_anti hb.le hrs
      linarith only [h.1,h.2,hh]
    have hm := affineOnPair_mono hab
    refine ⟨?_,?_⟩
    · by_contra! h'
      have hh := hm h'
      linarith only [hh,hz,h.1]
    · by_contra! h'
      have hh := hm h'
      linarith only [hh,hz,h.2]
  · have hab : b≤a := by
      by_contra! hb
      have hh := affineOnPair_mono hb.le hrs
      linarith only [h.1,h.2,hh]
    have hm := affineOnPair_anti hab
    refine ⟨?_,?_⟩
    · by_contra! h'
      have hh := hm h'
      linarith only [hh,hz,h.1]
    · by_contra! h'
      have hh := hm h'
      linarith only [hh,hz,h.2]

/-- Consecutive cut vertices never omit an interior sign change. -/
theorem seedPair_noCross (e : SeedEdge m) (p q : SeedID m)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b)
    (hpq : (p,q) ∈ seedPairs (seedPath old rows ends u e)) (j : Fin 2) :
    ¬ Opposite (endpointGate old rows ends u p j) (endpointGate old rows ends u q j) := by
  let t := seedTime old rows ends u e
  have ⟨hp,hq⟩ := seedPairs_mem hpq
  have hsp := seedPath_points e ha hb hne p hp
  have hsq := seedPath_points e ha hb hne q hq
  have hs := seedPath_sorted e ha hb hne
  have hle := pair_order hs hpq
  intro hcross
  have he (c : SeedID m) (hc : c ∈ seedPath old rows ends u e) :
      endpointGate old rows ends u c j =
        affineOnPair (endpointGate old rows ends u e.a j) (endpointGate old rows ends u e.b j) (t c) := by
    unfold endpointGate
    rw [(seedPath_points e ha hb hne c hc).2,gateAt_interp]
    rfl
  rw [he p hp,he q hq] at hcross
  have hends := opposite_endpoints hsp.1 hsq.1 hcross
  have hr : strictCross old rows ends u e j := hends
  have hroot := (crossing_time e j hr).2.2
  have hmid := between_opposite_root hle hcross hroot
  have hmem := seedPath_cut_mem e j hr
  have hno := adjacent_no_between t hs hpq hmem
  apply hno
  dsimp [t]
  rw [seedTime_cut e j hr ha hb hne]
  exact hmid

def digit (x : ℝ) : ℕ := if 0<x then 2 else if x<0 then 0 else 1

theorem scalar_slice_digit {a b s : ℝ} (hs : 0<s ∧ s<1) (hn : ¬ Opposite a b) :
    digit (affineOnPair a b s) =
      (if 0<a ∨ 0<b then 2 else if a<0 ∨ b<0 then 0 else 1) := by
  have hsa : 0<1-s := by linarith [hs.2]
  by_cases hp : 0<a ∨ 0<b
  · have ha : 0≤a := by
      by_contra! h
      apply hn; left; exact ⟨h,by rcases hp with h'|h' <;> first | exact h' | linarith⟩
    have hb : 0≤b := by
      by_contra! h
      apply hn; right; exact ⟨by rcases hp with h'|h' <;> first | exact h' | linarith,h⟩
    have hpos : 0<affineOnPair a b s := by
      unfold affineOnPair
      rcases hp with h|h
      · exact add_pos_of_pos_of_nonneg (mul_pos hsa h) (mul_nonneg hs.1.le hb)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hsa.le ha) (mul_pos hs.1 h)
    simp [digit,hp,hpos]
  · push_neg at hp
    by_cases hneg : a<0 ∨ b<0
    · have hlt : affineOnPair a b s<0 := by
        unfold affineOnPair
        rcases hneg with h|h
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hsa h) (mul_nonpos_of_nonneg_of_nonpos hs.1.le hp.2)
        · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hsa.le hp.1) (mul_neg_of_pos_of_neg hs.1 h)
      simp [digit,hlt,not_lt.mpr hlt.le,not_lt.mpr hp.1,not_lt.mpr hp.2,hneg]
    · push_neg at hneg
      have hA : a=0 := le_antisymm hp.1 hneg.1
      have hB : b=0 := le_antisymm hp.2 hneg.2
      simp [digit,affineOnPair,hA,hB]

/-- ReLU transforms the closed subinterval affinely. Zero-valued endpoints
and gates constant at zero are covered without requiring a strict sign. -/
theorem scalar_slice_relu {a b s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hn : ¬ Opposite a b) :
    max (affineOnPair a b s) 0 =
      (if 0<a ∨ 0<b then affineOnPair a b s else 0) := by
  have hsa : 0≤1-s := sub_nonneg.mpr hs.2
  by_cases hp : 0<a ∨ 0<b
  · have ha : 0≤a := by
      by_contra! h; apply hn; left
      exact ⟨h,by rcases hp with h'|h' <;> first | exact h' | linarith⟩
    have hb : 0≤b := by
      by_contra! h; apply hn; right
      exact ⟨by rcases hp with h'|h' <;> first | exact h' | linarith,h⟩
    have hpos : 0≤affineOnPair a b s :=
      add_nonneg (mul_nonneg hsa ha) (mul_nonneg hs.1 hb)
    simp [hp,max_eq_left hpos]
  · have hp' := not_or.mp hp
    have hneg : affineOnPair a b s≤0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos hsa (le_of_not_gt hp'.1))
        (mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_not_gt hp'.2))
    simp [hp,max_eq_right hneg]

theorem interp_apply (u : σ→ℝ) (a : PRow σ) (x y : V 2) (t : ℝ) :
    a.apply u (interp x y t) = affineOnPair (a.apply u x) (a.apply u y) t := by
  simp [PRow.apply,interp,affineOnPair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

/-- The origin trits really are the three gate signs at every interior sample
of a primitive interval. Full coordinate masks, including zeros, are preserved. -/
theorem seedPair_interior_digit (e : SeedEdge m) (p q : SeedID m)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b)
    (hpq : (p,q) ∈ seedPairs (seedPath old rows ends u e))
    (r : ℝ) (hr : 0<r ∧ r<1) (j : Fin 2) :
    digit ((rows j).apply u (interp (seedValue old rows ends u p) (seedValue old rows ends u q) r)) =
      seedTrit old rows ends u p q j := by
  rw [interp_apply]
  exact scalar_slice_digit hr (seedPair_noCross e p q ha hb hne hpq j)

/-- Both endpoints of a masked incoming tag are the actual ReLU image,
even when one or both gates vanish at the endpoints. -/
theorem seedPair_gateImage_endpoint (e : SeedEdge m) (p q : SeedID m)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b)
    (hpq : (p,q) ∈ seedPairs (seedPath old rows ends u e))
    (hp : seedValid old rows ends u p) (hq : seedValid old rows ends u q) (j : Fin 2) :
    let M := seedMask old rows ends u p q
    (gateImage rows (seedAt old rows ends p) M).value u j = max (endpointGate old rows ends u p j) 0 ∧
    (gateImage rows (seedAt old rows ends q) M).value u j = max (endpointGate old rows ends u q j) 0 := by
  dsimp only
  rw [gateImage_correct u rows _ hp,gateImage_correct u rows _ hq]
  change (if seedMask old rows ends u p q j then endpointGate old rows ends u p j else 0)=_ ∧
    (if seedMask old rows ends u p q j then endpointGate old rows ends u q j else 0)=_
  have h := seedPair_noCross e p q ha hb hne hpq j
  have h0 := scalar_slice_relu ⟨le_rfl,zero_le_one⟩ h
  have h1 := scalar_slice_relu ⟨zero_le_one,le_rfl⟩ h
  simp only [affineOnPair,sub_zero,one_mul,zero_mul,add_zero] at h0
  simp only [affineOnPair,sub_self,zero_mul,one_mul,zero_add] at h1
  classical
  simp only [seedMask,decide_eq_true_eq]
  exact ⟨h0.symm,h1.symm⟩

theorem seedPath_sample_between (e : SeedEdge m)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b)
    (x : ℝ) (hx : 0<x ∧ x<1)
    (hc : ∀ j, strictCross old rows ends u e j → x ≠ rootTime old rows ends u e j) :
    ∃ p q : SeedID m, (p,q) ∈ seedPairs (seedPath old rows ends u e) ∧
      seedTime old rows ends u e p < x ∧ x < seedTime old rows ends u e q := by
  classical
  have ha0 := seedTime_a (old:=old) (rows:=rows) (ends:=ends) (u:=u) e
  have hb1 := seedTime_b e hne
  by_cases h0 : strictCross old rows ends u e 0
  · have ht0 := seedTime_cut e 0 h0 ha hb hne
    unfold seedPath
    rw [if_pos h0]
    by_cases h1 : strictCross old rows ends u e 1
    · have ht1 := seedTime_cut e 1 h1 ha hb hne
      rw [if_pos h1]
      by_cases ho : cutOrder old rows ends u e
      · rw [if_pos ho]
        by_cases h : x<rootTime old rows ends u e 0
        · exact ⟨e.a,cutSeed e.carrier 0,by simp [seedPairs],by rw [ha0]; exact hx.1,by rwa [ht0]⟩
        · have h' : rootTime old rows ends u e 0 < x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hc 0 h0))
          by_cases hQ : x < rootTime old rows ends u e 1
          · exact ⟨cutSeed e.carrier 0,cutSeed e.carrier 1,by simp [seedPairs],by rwa [ht0],by rwa [ht1]⟩
          · have hQ' := lt_of_le_of_ne (le_of_not_gt hQ) (Ne.symm (hc 1 h1))
            exact ⟨cutSeed e.carrier 1,e.b,by simp [seedPairs],by rwa [ht1],by rw [hb1]; exact hx.2⟩
      · rw [if_neg ho]
        by_cases h : x<rootTime old rows ends u e 1
        · exact ⟨e.a,cutSeed e.carrier 1,by simp [seedPairs],by rw [ha0]; exact hx.1,by rwa [ht1]⟩
        · have h' : rootTime old rows ends u e 1 < x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hc 1 h1))
          by_cases hQ : x < rootTime old rows ends u e 0
          · exact ⟨cutSeed e.carrier 1,cutSeed e.carrier 0,by simp [seedPairs],by rwa [ht1],by rwa [ht0]⟩
          · have hQ' := lt_of_le_of_ne (le_of_not_gt hQ) (Ne.symm (hc 0 h0))
            exact ⟨cutSeed e.carrier 0,e.b,by simp [seedPairs],by rwa [ht0],by rw [hb1]; exact hx.2⟩
    · rw [if_neg h1]
      by_cases h : x < rootTime old rows ends u e 0
      · exact ⟨e.a,cutSeed e.carrier 0,by simp [seedPairs],by rw [ha0]; exact hx.1,by rwa [ht0]⟩
      · have h' := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hc 0 h0))
        exact ⟨cutSeed e.carrier 0,e.b,by simp [seedPairs],by rwa [ht0],by rw [hb1]; exact hx.2⟩
  · unfold seedPath
    rw [if_neg h0]
    by_cases h1 : strictCross old rows ends u e 1
    · have ht1 := seedTime_cut e 1 h1 ha hb hne
      rw [if_pos h1]
      by_cases h : x < rootTime old rows ends u e 1
      · exact ⟨e.a,cutSeed e.carrier 1,by simp [seedPairs],by rw [ha0]; exact hx.1,by rwa [ht1]⟩
      · have h' := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hc 1 h1))
        exact ⟨cutSeed e.carrier 1,e.b,by simp [seedPairs],by rwa [ht1],by rw [hb1]; exact hx.2⟩
    · rw [if_neg h1]
      exact ⟨e.a,e.b,by simp [seedPairs],by rw [ha0]; exact hx.1,by rw [hb1]; exact hx.2⟩

theorem interp_assoc (a b : V 2) (r s t : ℝ) :
    interp (interp a b r) (interp a b s) t = interp a b ((1-t)*r+t*s) := by
  funext j; simp [interp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem edgeAt_slice (e : SeedEdge m) (p q : SeedID m)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b)
    (hpq : (p,q) ∈ seedPairs (seedPath old rows ends u e)) (x : ℝ)
    (hx₀ : seedTime old rows ends u e p < x) (hx₁ : x < seedTime old rows ends u e q) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ edgeAt old rows ends u e x =
      interp (seedValue old rows ends u p) (seedValue old rows ends u q) r := by
  obtain ⟨hp,hq⟩ := seedPairs_mem hpq
  let a := seedTime old rows ends u e p
  let b := seedTime old rows ends u e q
  have hden : 0<b-a := by dsimp [a,b]; linarith
  let r := (x-a)/(b-a)
  refine ⟨r,div_pos (by dsimp [a]; linarith) hden,
    (div_lt_iff₀ hden).mpr (by dsimp [a,b]; linarith),?_⟩
  rw [(seedPath_points e ha hb hne p hp).2,(seedPath_points e ha hb hne q hq).2]
  unfold edgeAt
  rw [interp_assoc]
  congr 1
  change x=(1-r)*a+r*b
  dsimp [r]; field_simp [hden.ne']; ring

#print axioms seedPair_noCross
#print axioms seedPair_interior_digit
#print axioms seedPair_gateImage_endpoint
#print axioms seedPath_sample_between
#print axioms edgeAt_slice
end CWL.Geometry
