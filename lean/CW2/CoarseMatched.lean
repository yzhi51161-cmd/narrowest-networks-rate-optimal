import CW2.MergeCoarse2
import CW2.PiecewiseAffine

noncomputable section
namespace CW2

private def inSlope (u : ℕ→ℕ→ℝ) (i : ℕ) : ℝ :=
  if i=0 then 0 else u i 0-u (i-1) 2
private def firstSlope (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) := (u i 1-u i 0)/a
private def nextSlope (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) := (u i 2-u i 1)/a
private def midKnot (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) : ℝ×ℝ :=
  (startX (2*a) i+a,nextSlope a u i-firstSlope a u i)
private def joinKnot (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) : ℝ×ℝ :=
  (startX (2*a) i,firstSlope a u i-inSlope u i)
private def exitKnot (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) (s : ℝ) : ℝ×ℝ :=
  (startX (2*a) i+2*a,s-nextSlope a u i)

private def midPrefix (a : ℝ) (u : ℕ→ℕ→ℝ) : ℕ→List (ℝ×ℝ)
  | 0 => []
  | i+1 => midPrefix a u i ++ [midKnot a u i]
private def joinPrefix (a : ℝ) (u : ℕ→ℕ→ℝ) : ℕ→List (ℝ×ℝ)
  | 0 => []
  | i+1 => joinPrefix a u i ++ [joinKnot a u i,exitKnot a u i (inSlope u (i+1))]

/-- The residual word has exactly one genuine midpoint slope jump per row. -/
def coarseMid (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) : HingeSum :=
  ⟨0,0,midPrefix a u (m+1)⟩
/-- The complementary word has no inner row or gap breakpoints. -/
def coarseJoin (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) : HingeSum :=
  ⟨u 0 0,0,joinPrefix a u m ++ [joinKnot a u m, exitKnot a u m 0]⟩

private theorem midPrefix_length (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    (midPrefix a u i).length=i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [midPrefix,ih]
theorem coarseMid_length (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) :
    (coarseMid a u m).knots.length=m+1 := midPrefix_length a u _

private theorem prefix_eval (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) (x : ℝ)
    (tail : List Segment) :
    hingeTerms (jumpKnots 0 0 (coarse2Prefix a u i ++ tail)) x =
      hingeTerms (midPrefix a u i) x+hingeTerms (joinPrefix a u i) x+
        hingeTerms (jumpKnots (startX (2*a) i) (inSlope u i) tail) x := by
  induction i generalizing tail with
  | zero => simp [coarse2Prefix,midPrefix,joinPrefix,startX,inSlope,hingeTerms]
  | succ i ih =>
    simp only [coarse2Prefix,List.append_assoc]
    rw [ih]
    simp only [coarse2Core,coarse2Gap,List.cons_append,List.nil_append,
      jumpKnots,midPrefix,joinPrefix,hingeTerms_append,hingeTerms,
      midKnot,joinKnot,exitKnot,firstSlope,nextSlope,inSlope,Nat.succ_ne_zero,
      if_false,Nat.succ_sub_one,div_one]
    have h1 : startX (2*a) (i+1) = startX (2*a) i+a+a+1 := by
      simp [startX,Nat.cast_add]; ring
    rw [h1]
    have h2 : startX (2*a) i+2*a=startX (2*a) i+a+a := by ring
    rw [h2]
    ring

theorem coarse_split_eq (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) (x : ℝ) :
    (globalCoarse2 a u m).run x = (coarseJoin a u m).run x+(coarseMid a u m).run x := by
  simp only [globalCoarse2,polyline,coarse2All,HingeSum.run,coarseJoin,coarseMid,
    zero_mul,add_zero,zero_add,prefix_eval,midPrefix,hingeTerms_append,
    coarse2Core,jumpKnots,hingeTerms,midKnot,joinKnot,exitKnot,firstSlope,nextSlope]
  have he : startX (2*a) m+2*a=startX (2*a) m+a+a := by ring
  rw [he]
  ring

private theorem joinPrefix_positions (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) :
    ∀ k∈(joinPrefix a u m).map Prod.fst,
      ∃ i<m, k=startX (2*a) i ∨ k=startX (2*a) i+2*a := by
  induction m with
  | zero => simp [joinPrefix]
  | succ m ih =>
    intro k hk
    simp only [joinPrefix,List.map_append,List.map_cons,List.map_nil,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false,joinKnot,exitKnot] at hk
    rcases hk with h|h|h
    · obtain ⟨i,hi,he⟩ := ih k h
      exact ⟨i,by omega,he⟩
    · exact ⟨m,by omega,Or.inl h⟩
    · exact ⟨m,by omega,Or.inr h⟩

theorem coarseJoin_positions (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) :
    ∀ k∈(coarseJoin a u m).knots.map Prod.fst,
      ∃ i≤m, k=startX (2*a) i ∨ k=startX (2*a) i+2*a := by
  intro k hk
  simp only [coarseJoin,List.map_append,List.map_cons,List.map_nil,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,joinKnot,exitKnot] at hk
  rcases hk with h|h|h
  · obtain ⟨i,hi,he⟩ := joinPrefix_positions a u m k h
    exact ⟨i,hi.le,he⟩
  · exact ⟨m,le_rfl,Or.inl h⟩
  · exact ⟨m,le_rfl,Or.inr h⟩

private theorem rowEnd_le_next {P : ℝ} (hP : 0<P) {i j : ℕ} (hij : i<j) :
    startX P i+P≤startX P j := by
  have hi : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast hij
  simp only [startX]
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤P+1 by linarith)]

private theorem coarse_terms_aff (l : List (ℝ×ℝ)) (a b : ℝ)
    (hl : ∀ k∈l.map Prod.fst, k≤a ∨ b≤k) :
    ∃ u v : ℝ, ∀ x∈Set.Icc a b, hingeTerms l x=u+v*x := by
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

private theorem coarseJoin_interval_aux (p : HingeSum) (a b : ℝ)
    (h : ∀ k∈p.knots.map Prod.fst, k≤a ∨ b≤k) :
    ∃ u v : ℝ, ∀ x∈Set.Icc a b, p.run x=u+v*x := by
  obtain ⟨u,v,h⟩ := coarse_terms_aff p.knots a b h
  exact ⟨p.constant+u,p.slope+v,fun x hx => by rw [HingeSum.run,h x hx]; ring⟩

theorem coarseJoin_row_affine {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (m i : ℕ) :
    ∃ v b : ℝ, ∀ X∈Set.Icc (startX (2*a) i) (startX (2*a) i+2*a),
      (coarseJoin a u m).run X = v*X+b := by
  have hterms : ∀ k∈(coarseJoin a u m).knots.map Prod.fst,
      k≤startX (2*a) i ∨ startX (2*a) i+2*a≤k := by
    intro k hk
    obtain ⟨j,hj,he⟩ := coarseJoin_positions a u m k hk
    rcases lt_trichotomy j i with hji|hji|hij
    · have hh := rowEnd_le_next (show 0<2*a by positivity) hji
      left; rcases he with h|h <;> rw [h] <;> linarith
    · subst j; rcases he with h|h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
    · have hh := rowEnd_le_next (show 0<2*a by positivity) hij
      right; rcases he with h|h <;> rw [h] <;> linarith
  obtain ⟨c,v,hc⟩ := coarseJoin_interval_aux (coarseJoin a u m) _ _ hterms
  exact ⟨v,c,fun X hX => by rw [hc X hX]; ring⟩

theorem coarseJoin_gap_affine {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (m i : ℕ) :
    ∃ v b : ℝ, ∀ X∈Set.Icc (startX (2*a) i+2*a) (startX (2*a) (i+1)),
      (coarseJoin a u m).run X = v*X+b := by
  have hterms : ∀ k∈(coarseJoin a u m).knots.map Prod.fst,
      k≤startX (2*a) i+2*a ∨ startX (2*a) (i+1)≤k := by
    intro k hk
    obtain ⟨j,hj,he⟩ := coarseJoin_positions a u m k hk
    by_cases hji : j ≤ i
    · have h : startX (2*a) j≤startX (2*a) i := by
        unfold startX
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hji) (by positivity)
      left; rcases he with e|e <;> rw [e] <;> linarith
    · have h : startX (2*a) (i+1)≤startX (2*a) j := by
        unfold startX
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1≤j by omega)) (by positivity)
      right; rcases he with e|e <;> rw [e] <;> linarith
  obtain ⟨c,v,hc⟩ := coarseJoin_interval_aux (coarseJoin a u m) _ _ hterms
  exact ⟨v,c,fun X hX => by rw [hc X hX]; ring⟩

end CW2
