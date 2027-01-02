import CWL.Geometry

/-! A finite, complete first-contact list for two oriented planar segments:
apart from a genuine transverse line crossing, their earliest contact on the
old segment is its initial point or an endpoint of the incoming segment.
Includes collinear overlaps, reversed orientation, and point degeneracies. -/
noncomputable section
namespace CWL.Geometry
open CW4 Set

theorem Wire.continuous_param (e : Wire 2) : Continuous e.atParam := by
  change Continuous (fun s : ℝ => s • e.dir + e.base); fun_prop

theorem parallel_direction {e f : Wire 2} (hf : f.dir ≠ 0) (hd : crossDen e f = 0) :
    ∃ r : ℝ, e.dir = r • f.dir := by
  simp only [crossDen,cross] at hd
  by_cases hx : f.dir 0 = 0
  · have hy : f.dir 1 ≠ 0 := by
      intro hy; apply hf; funext j; fin_cases j <;> simp [hx,hy]
    refine ⟨e.dir 1/f.dir 1,?_⟩
    funext j; fin_cases j
    · change e.dir 0 = e.dir 1/f.dir 1 * f.dir 0
      rw [hx,mul_zero]
      exact (mul_eq_zero.mp (by simpa [hx] using hd : e.dir 0*f.dir 1 = 0)).resolve_right hy
    · simp [hy]
  · refine ⟨e.dir 0/f.dir 0,?_⟩
    funext j; fin_cases j
    · simp [hx]
    · change e.dir 1 = e.dir 0 / f.dir 0 * f.dir 1
      field_simp [hx]; linarith

def SegmentHit (e f : Wire 2) (s t : ℝ) :=
  s ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 ∧ e.atParam s = f.atParam t

def Earliest (e f : Wire 2) (s : ℝ) :=
  ∀ a b, SegmentHit e f a b → s ≤ a

theorem earliest_segment_candidate {e f : Wire 2} {s t : ℝ}
    (hh : SegmentHit e f s t) (hfirst : Earliest e f s) :
    e.atParam s = e.atParam 0 ∨ e.atParam s = f.atParam 0 ∨ e.atParam s = f.atParam 1 ∨
      (crossDen e f ≠ 0 ∧ e.atParam s = crossPoint e f) := by
  obtain ⟨hs,ht,hit⟩ := hh
  by_cases d : crossDen e f ≠ 0
  · exact Or.inr (Or.inr (Or.inr ⟨d,Wire.crossing_eq hit d⟩))
  by_cases u : s=0
  · exact Or.inl (congrArg e.atParam u)
  by_cases v : t=0
  · exact Or.inr (Or.inl (hit.trans (congrArg f.atParam v)))
  by_cases v' : t=1
  · exact Or.inr (Or.inr (Or.inl (hit.trans (congrArg f.atParam v'))))
  by_cases z : f.dir = 0
  · exact Or.inr (Or.inl (hit.trans (by simp [Wire.atParam,z])))
  obtain ⟨coef,hd⟩ := parallel_direction z (not_ne_iff.mp d)
  have hu : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm u)
  have hv : t ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm v), lt_of_le_of_ne ht.2 v'⟩
  let U := (fun r : ℝ => t-coef*r) ⁻¹' Ioo (0:ℝ) 1
  have hopen : IsOpen U := isOpen_Ioo.preimage (by fun_prop)
  have h0 : (0:ℝ) ∈ U := by simpa [U] using hv
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  let r := min s δ / 2
  have hr : 0 < r := div_pos (lt_min hu hδ) (by norm_num)
  have hrs : r ≤ s := by dsimp [r]; linarith [min_le_left s δ]
  have hrd : r < δ := by dsimp [r]; linarith [min_le_right s δ]
  have hrU : r ∈ U := hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr] using hrd)
  have hh' : e.atParam (s-r) = f.atParam (t-coef*r) := by
    funext j
    have h := congrFun hit j
    have hD := congrFun hd j
    change e.dir j = coef*f.dir j at hD
    simp only [Wire.atParam_coord,hD] at h ⊢
    linear_combination h
  have p := hfirst (s-r) (t-coef*r) ⟨⟨sub_nonneg.mpr hrs, by linarith [hs.2]⟩,
    ⟨hrU.1.le,hrU.2.le⟩,hh'⟩
  exact False.elim ((not_le.mpr (sub_lt_self s hr)) p)

/-- The earliest contact required by the stack algorithm exists even for
closed collinear overlaps. -/
theorem has_earliest_contact {e f : Wire 2} (h : ∃ s t, SegmentHit e f s t) :
    ∃ s t, SegmentHit e f s t ∧ Earliest e f s := by
  let K := Icc (0:ℝ) 1 ∩ e.atParam ⁻¹' (f.atParam '' Icc (0:ℝ) 1)
  have hc : IsCompact K := isCompact_Icc.inter_right
    ((isCompact_Icc.image f.continuous_param).isClosed.preimage e.continuous_param)
  obtain ⟨s',t',hs',ht',hit'⟩ := h
  have hn : K.Nonempty := ⟨s',hs',t',ht',hit'.symm⟩
  obtain ⟨s,hs,hmin⟩ := hc.exists_isLeast hn
  obtain ⟨hs, t,ht,hit⟩ := hs
  refine ⟨s,t,⟨hs,ht,hit.symm⟩,?_⟩
  rintro a b ⟨ha,hb,hab⟩
  exact hmin ⟨ha,b,hb,hab.symm⟩

/-- A straight portion remembers its canonical carrier, irrespective of
its local orientation or its two trim parameters. -/
theorem interpolate_on_carrier {e E : Wire 2} {a b : ℝ}
    (h₀ : e.atParam 0 = E.atParam a) (h₁ : e.atParam 1 = E.atParam b) (s : ℝ) :
    e.atParam s = E.atParam ((1-s)*a+s*b) := by
  funext j; have hx := congrFun h₀ j; have hy := congrFun h₁ j
  simp only [Wire.atParam_coord] at hx hy ⊢
  linear_combination (1-s)*hx+s*hy

theorem dir_of_carrier {e E : Wire 2} {a b : ℝ}
    (h₀ : e.atParam 0 = E.atParam a) (h₁ : e.atParam 1 = E.atParam b) :
    ∀ j, e.dir j = (b-a)*E.dir j := by
  intro j; have hx := congrFun h₀ j; have hy := congrFun h₁ j
  simp only [Wire.atParam_coord] at hx hy
  linear_combination hy-hx

/-- In the nonparallel case the fourth candidate is the intersection of the
two ORIGINAL catalogue carriers, not a rational expression involving prior
transient trimming coordinates. This prevents an iterated degree blow-up. -/
theorem earliest_catalog_candidate {e f E F : Wire 2} {a b a' b' s t : ℝ}
    (h₀ : e.atParam 0 = E.atParam a) (h₁ : e.atParam 1 = E.atParam b)
    (h'₀ : f.atParam 0 = F.atParam a') (h'₁ : f.atParam 1 = F.atParam b')
    (h : SegmentHit e f s t) (hfirst : Earliest e f s) :
    e.atParam s = e.atParam 0 ∨ e.atParam s = f.atParam 0 ∨ e.atParam s = f.atParam 1 ∨
    (crossDen E F ≠ 0 ∧ e.atParam s = crossPoint E F) := by
  rcases earliest_segment_candidate h hfirst with hc | hc | hc | ⟨hd,_⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl hc))
  · have hD : crossDen E F ≠ 0 := by
      intro hz; apply hd
      have he := dir_of_carrier h₀ h₁
      have hf := dir_of_carrier h'₀ h'₁
      unfold crossDen cross at hz ⊢
      simp only [he,hf]
      linear_combination ((b-a)*(b'-a'))*hz
    have he := interpolate_on_carrier h₀ h₁ s
    have hf := interpolate_on_carrier h'₀ h'₁ t
    exact Or.inr (Or.inr (Or.inr ⟨hD,he.trans (Wire.crossing_eq (he.symm.trans (h.2.2.trans hf)) hD)⟩))

#print axioms has_earliest_contact
#print axioms earliest_catalog_candidate
end CWL.Geometry
