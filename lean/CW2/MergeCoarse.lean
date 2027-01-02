import CW2.CoreCoordinates
import CW2.CoarseGrid
import CW2.Deposition

noncomputable section
namespace CW2

/-- Insert a slope jump, adding its coefficient to the first existing knot
with that abscissa. Repeated abscissae already in the word are harmless. -/
def addKnot (z : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [z]
  | w::ws => if z.1 = w.1 then (w.1,w.2+z.2)::ws else w::addKnot z ws

theorem addKnot_eval (z : ℝ×ℝ) (l : List (ℝ×ℝ)) (x : ℝ) :
    hingeTerms (addKnot z l) x = z.2 * max (x-z.1) 0 + hingeTerms l x := by
  induction l with
  | nil => simp [addKnot,hingeTerms]
  | cons w l ih =>
    rcases z with ⟨t,k⟩
    rcases w with ⟨u,b⟩
    by_cases h : t=u
    · subst t; simp [addKnot,hingeTerms]; ring
    · simp [addKnot,h,hingeTerms,ih]; ring

theorem addKnot_positions {z : ℝ×ℝ} {l : List (ℝ×ℝ)}
    (hz : z.1 ∈ l.map Prod.fst) :
    (addKnot z l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => simp at hz
  | cons w l ih =>
    by_cases h : z.1=w.1
    · simp [addKnot,h]
    · have ht : z.1∈l.map Prod.fst := by
        simpa [List.map_cons,List.mem_cons,h] using hz
      simp [addKnot,h,ih ht]

theorem addKnot_length {z : ℝ×ℝ} {l : List (ℝ×ℝ)}
    (hz : z.1 ∈ l.map Prod.fst) :
    (addKnot z l).length = l.length := by
  have h := congrArg List.length (addKnot_positions hz)
  simpa using h

def mergeKnots (l : List (ℝ×ℝ)) : List (ℝ×ℝ) → List (ℝ×ℝ)
  | [] => l
  | z::zs => mergeKnots (addKnot z l) zs

theorem mergeKnots_eval (l r : List (ℝ×ℝ)) (x : ℝ) :
    hingeTerms (mergeKnots l r) x = hingeTerms l x + hingeTerms r x := by
  induction r generalizing l with
  | nil => simp [mergeKnots,hingeTerms]
  | cons z zs ih =>
    rcases z with ⟨t,k⟩
    rw [mergeKnots,ih,addKnot_eval,hingeTerms]; ring

theorem mergeKnots_positions {l r : List (ℝ×ℝ)}
    (hs : ∀ z∈r.map Prod.fst, z∈l.map Prod.fst) :
    (mergeKnots l r).map Prod.fst = l.map Prod.fst := by
  induction r generalizing l with
  | nil => rfl
  | cons z zs ih =>
    have hz : z.1∈l.map Prod.fst := hs z.1 (by simp)
    have he := addKnot_positions hz
    have ht : ∀ t∈zs.map Prod.fst, t∈(addKnot z l).map Prod.fst := by
      rw [he]; intro t ht
      exact hs t (by simp [ht])
    rw [mergeKnots,ih ht,he]

def HingeSum.merge (g h : HingeSum) : HingeSum :=
  ⟨g.constant+h.constant,g.slope+h.slope,mergeKnots g.knots h.knots⟩

@[simp] theorem HingeSum.merge_run (g h : HingeSum) (x : ℝ) :
    (g.merge h).run x = g.run x + h.run x := by
  simp [HingeSum.merge,HingeSum.run,mergeKnots_eval]; ring

theorem HingeSum.merge_positions {g h : HingeSum}
    (hs : ∀ z∈h.knots.map Prod.fst, z∈g.knots.map Prod.fst) :
    (g.merge h).knots.map Prod.fst = g.knots.map Prod.fst :=
  mergeKnots_positions hs

theorem HingeSum.merge_length {g h : HingeSum}
    (hs : ∀ z∈h.knots.map Prod.fst, z∈g.knots.map Prod.fst) :
    (g.merge h).knots.length = g.knots.length := by
  have h := congrArg List.length (HingeSum.merge_positions hs)
  simpa using h

@[simp] theorem scale_positions (g : HingeSum) (t : ℝ) :
    (g.scale t).knots.map Prod.fst = g.knots.map Prod.fst := by
  simp [HingeSum.scale,List.map_map,Function.comp_def]

/-- The abscissae of a piecewise-linear word depend only on the horizontal
segment lengths, not the rises or the initial/terminal derivatives. -/
def knotPoints (a : ℝ) : List Segment → List ℝ
  | [] => [a]
  | z::zs => a::knotPoints (a+z.1) zs

@[simp] theorem jumpKnots_points (a old : ℝ) (l : List Segment) :
    (jumpKnots a old l).map Prod.fst = knotPoints a l := by
  induction l generalizing a old with
  | nil => simp [knotPoints,jumpKnots]
  | cons z l ih => simp [knotPoints,jumpKnots,ih]

@[simp] theorem polyline_points (a b : ℝ) (l : List Segment) :
    (polyline a b l).knots.map Prod.fst = knotPoints a l := by
  simp [polyline]

@[simp] theorem knotPoints_start (a : ℝ) (l : List Segment) :
    a∈knotPoints a l := by
  cases l <;> simp [knotPoints]

theorem knotPoints_end (a : ℝ) (l : List Segment) :
    a+widths l ∈ knotPoints a l := by
  induction l generalizing a with
  | nil => simp [knotPoints,widths]
  | cons z l ih =>
    simp only [widths,knotPoints,List.mem_cons]
    right
    rw [←add_assoc]
    exact ih _

theorem knotPoints_append (a x : ℝ) (l r : List Segment) :
    x∈knotPoints a (l++r) ↔
      x∈knotPoints a l ∨ x∈knotPoints (a+widths l) r := by
  induction l generalizing a with
  | nil =>
    simp only [List.nil_append, widths,add_zero,knotPoints,List.mem_singleton]
    constructor
    · exact Or.inr
    · intro h; rcases h with h|h
      · subst x; exact knotPoints_start a r
      · exact h
  | cons z l ih =>
    simp only [List.cons_append,knotPoints,List.mem_cons,ih,widths,add_assoc]
    exact or_assoc.symm

theorem core_knots_subset (s a v : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    ∀ x∈knotPoints s [(4*a,v)], x∈knotPoints s (coarseCore a u i) := by
  intro x hx
  simp only [knotPoints,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e|e
  · subst x; exact knotPoints_start _ _
  · subst x
    rw [←coarseCore_widths a u i]
    exact knotPoints_end _ _

theorem prefix_knots_subset (a η : ℝ) (u : ℕ→ℕ→ℝ) (code : ℕ→ℝ) (m : ℕ) :
    ∀ x∈knotPoints 0 ((prefixLegs η (4*a) code m).map Leg.horizontal),
      x∈knotPoints 0 (coarsePrefix a u m) := by
  induction m with
  | zero => simp [prefixLegs,coarsePrefix]
  | succ i ih =>
    intro x hx
    simp only [prefixLegs,List.map_append,List.map_cons,List.map_nil] at hx
    rw [knotPoints_append] at hx
    unfold coarsePrefix
    rw [List.append_assoc,knotPoints_append]
    have hwidth : widths ((prefixLegs η (4*a) code i).map Leg.horizontal) =
        widths (coarsePrefix a u i) := by
      rw [horizontal_widths,(prefix_sums η (4*a) code i).1,coarsePrefix_widths]
      rfl
    rcases hx with h | h
    · exact Or.inl (ih x h)
    · right
      change x∈knotPoints (0+widths ((prefixLegs η (4*a) code i).map Leg.horizontal))
        ([ (coreLeg η (4*a) i).horizontal ] ++ [ (joinLeg η (4*a) code i).horizontal ]) at h
      rw [hwidth,knotPoints_append] at h
      rw [knotPoints_append,coarseCore_widths]
      rcases h with h|h
      · left; exact core_knots_subset _ _ _ u i x h
      · right
        simpa [widths,knotPoints,Leg.horizontal,coreLeg,joinLeg,coarseGap] using h

/-- In the final horizontal coordinate every loader knot is a coarse knot.
Thus adding the coarse correction to the last inverse shear creates no
extra breakpoints. -/
theorem merge_coarse_knots (a η : ℝ) (code : ℕ→ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) :
    ∀ x∈(layoutG η (4*a) code m).knots.map Prod.fst,
      x∈(globalCoarse a u m).knots.map Prod.fst := by
  intro x hx
  simp only [layoutG,codeSpline,globalCoarse,polyline_points,rowLegs,List.map_append,List.map_cons,List.map_nil] at hx ⊢
  rw [coarseAll,knotPoints_append]
  rw [knotPoints_append] at hx
  rcases hx with h|h
  · exact Or.inl (prefix_knots_subset a η u code m x h)
  · right
    have hwidth : widths ((prefixLegs η (4*a) code m).map Leg.horizontal) =
        widths (coarsePrefix a u m) := by
      rw [horizontal_widths,(prefix_sums η (4*a) code m).1,coarsePrefix_widths]
      rfl
    rw [hwidth] at h
    exact core_knots_subset _ _ _ u m x h

/-- The inverse's last shear and the coarse output shear have the same
input coordinate and can be combined exactly. -/
def unloadCoarse (g h G : HingeSum) (ε : ℝ) : Point→Point :=
  shearY ((G.scale ε).merge (g.scale (-1))).run ∘ (Affine.swap.run ∘ shearY h.neg.run)

theorem unloadCoarse_eq (g h G : HingeSum) (ε : ℝ) :
    unloadCoarse g h G ε = shearY (G.scale ε).run ∘ unloader g.run h.run := by
  funext z
  apply Prod.ext <;> simp [unloadCoarse,shearY,unloader,sub_eq_add_neg] <;> ring

theorem compiles_unload_coarse {α : ℝ} (ha : 0<α) (hb : α<1)
    (g h G : HingeSum) (ε : ℝ)
    (hs : ∀ x∈g.knots.map Prod.fst, x∈G.knots.map Prod.fst) :
    Compiles α (2*h.knots.length+2*G.knots.length)
      (shearY (G.scale ε).run ∘ unloader g.run h.run) := by
  let H := (G.scale ε).merge (g.scale (-1))
  have h1 : H.knots.length=G.knots.length := by
    have e : H.knots.length=(G.scale ε).knots.length :=
      HingeSum.merge_length (by simpa using hs)
    simpa using e
  have hc := compiles_seq
    (compiles_seq (compiles_shearY ha hb h.neg) (compiles_affine α Affine.swap))
    (compiles_shearY ha hb H)
  rw [←unloadCoarse_eq]
  rw [HingeSum.neg_length,h1,Nat.add_zero] at hc
  exact hc

end CW2
