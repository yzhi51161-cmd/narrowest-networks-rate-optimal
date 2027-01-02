import CW2.HingeWord

noncomputable section
namespace CW2
open Set

/-- Continuous and affine between finitely many real breakpoints, including both endpoints. -/
def ContinuousPiecewiseAffine (F : ℝ→ℝ) : Prop :=
  Continuous F ∧ ∃ l : List ℝ, ∀ a b : ℝ, a≤b →
    (∀ k∈l, k≤a ∨ b≤k) → ∃ u v : ℝ, ∀ x∈Icc a b, F x=u+v*x

@[fun_prop] theorem hingeTerms_continuous (l : List (ℝ×ℝ)) : Continuous (hingeTerms l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    rcases p with ⟨t,k⟩
    change Continuous (fun x : ℝ => k*max (x-t) 0+hingeTerms l x)
    fun_prop

@[fun_prop] theorem HingeSum.continuous (p : HingeSum) : Continuous p.run := by
  unfold HingeSum.run; fun_prop

private theorem terms_aff (l : List (ℝ×ℝ)) (a b : ℝ)
    (hl : ∀ k∈l.map Prod.fst, k≤a ∨ b≤k) :
    ∃ u v : ℝ, ∀ x∈Icc a b, hingeTerms l x=u+v*x := by
  induction l with
  | nil => exact ⟨0,0,by intro x hx; simp [hingeTerms]⟩
  | cons z l ih =>
    obtain ⟨t,k⟩ := z
    obtain ⟨u,v,h⟩ := ih (fun k hk => hl _ (by simp [hk]))
    obtain hta|hbt := hl t (by simp)
    · refine ⟨u-k*t,v+k,?_⟩
      intro x hx
      rw [hingeTerms,h x hx,max_eq_left (sub_nonneg.mpr (hta.trans hx.1))]
      ring
    · refine ⟨u,v,?_⟩
      intro x hx
      rw [hingeTerms,h x hx,max_eq_right (sub_nonpos.mpr (hx.2.trans hbt))]
      ring

theorem HingeSum.piecewiseAffine (p : HingeSum) : ContinuousPiecewiseAffine p.run := by
  refine ⟨p.continuous,p.knots.map Prod.fst,?_⟩
  intro a b _ h
  obtain ⟨u,v,h⟩ := terms_aff p.knots a b h
  exact ⟨p.constant+u,p.slope+v,fun x hx => by rw [HingeSum.run,h x hx]; ring⟩

end CW2
