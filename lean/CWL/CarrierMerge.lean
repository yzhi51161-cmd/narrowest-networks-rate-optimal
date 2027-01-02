import CWL.TaggedReplay

/-! Reinitializing the next layer's vertices: neighboring collinear tagged
segments have a common carrier line as sets; neighboring transverse
segments meet at the original canonical two-line intersection. The latter
has a non-pole homogeneous representation rebuilt from the two line IDs,
not from coordinates that have already been trimmed. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial Set
variable {σ : Type*} {m n : ℕ}

theorem crossDen_swap (e f : Wire 2) : crossDen f e = -crossDen e f := by
  unfold crossDen cross; ring

theorem parallel_range_subset {e f : Wire 2} (hf : f.dir ≠ 0) (par : crossDen e f = 0)
    {s t : ℝ} (meet : e.atParam s=f.atParam t) : range e.atParam ⊆ range f.atParam := by
  obtain ⟨r,he⟩ := parallel_direction hf par
  rintro x ⟨a,rfl⟩
  refine ⟨t+(a-s)*r,?_⟩
  funext j; have h := congrFun meet j; have hd := congrFun he j
  change e.dir j = r*f.dir j at hd
  simp only [Wire.atParam_coord,hd] at h ⊢
  linear_combination -h

theorem parallel_range_eq {e f : Wire 2} (he : e.dir ≠ 0) (hf : f.dir ≠ 0)
    (par : crossDen e f=0) {s t : ℝ} (meet : e.atParam s=f.atParam t) :
    range e.atParam = range f.atParam :=
  Set.Subset.antisymm (parallel_range_subset hf par meet)
    (parallel_range_subset he (by rw [crossDen_swap,par,neg_zero]) meet.symm)

theorem ready_nondegenerate {P : SiteMap σ m n} {W : Fin n→PWire σ} {w} {e}
    (h : Ready P W w e) (hne : (P e.a).value w ≠ (P e.b).value w) :
    ((W e.carrier).evaluate w).dir ≠ 0 := by
  obtain ⟨s,hs⟩ := h.1.2; obtain ⟨t,ht⟩ := h.2.2
  intro hzero; apply hne
  rw [←hs,←ht]; simp [Wire.atParam,hzero]

abbrev CornerID (n : ℕ) := Fin 2 ⊕ (Fin n × Fin n)

def cornerValue (W : Fin n→PWire σ) (ends : Fin 2→HomPoint σ) :
    CornerID n → HomPoint σ
  | .inl i => ends i
  | .inr (j,k) => homOfCross (W j) (W k)

def asSeed : CornerID n → SeedID n
  | .inl i => .inl i
  | .inr (j,k) => .inr (.inl (j,k))

theorem seedAt_asSeed (W : Fin n→PWire σ) (rows : Fin 2→PRow σ)
    (ends : Fin 2→HomPoint σ) (q : CornerID n) :
    seedAt W rows ends (asSeed q) = cornerValue W ends q := by
  rcases q with i|⟨j,k⟩ <;> rfl

theorem transverse_seed_correct {P : SiteMap σ m n} {W : Fin n→PWire σ}
    {ends : Fin 2→HomPoint σ} {u} {e f : TaggedEdge m n}
    (he : Ready P W u e) (hf : Ready P W u f)
    (connected : (P e.b).value u = (P f.a).value u)
    (transverse : eval u (pDen (W e.carrier) (W f.carrier)) ≠ 0) :
    let site := cornerValue W ends (.inr (e.carrier,f.carrier))
    eval u site.den ≠ 0 ∧ site.value u = (P e.b).value u := by
  refine ⟨transverse,?_⟩; funext j
  obtain ⟨s,hs⟩ := he.2.2; obtain ⟨t,ht⟩ := hf.1.2
  exact (homOfCross_value u _ _ transverse (hs.trans (connected.trans ht.symm)) j).trans (congrFun hs j)

theorem parallel_ready_range {P : SiteMap σ m n} {W : Fin n→PWire σ} {u}
    {e f : TaggedEdge m n} (he : Ready P W u e) (hf : Ready P W u f)
    (ne₁ : (P e.a).value u ≠ (P e.b).value u) (ne₂ : (P f.a).value u ≠ (P f.b).value u)
    (connected : (P e.b).value u = (P f.a).value u)
    (para : eval u (pDen (W e.carrier) (W f.carrier))=0) :
    range ((W e.carrier).evaluate u).atParam = range ((W f.carrier).evaluate u).atParam := by
  obtain ⟨s,hs⟩ := he.2.2; obtain ⟨t,ht⟩ := hf.1.2
  exact parallel_range_eq (ready_nondegenerate he ne₁) (ready_nondegenerate hf ne₂)
    ((pDen_eval_cross ..).symm.trans para) (hs.trans (connected.trans ht.symm))

#print axioms transverse_seed_correct
#print axioms parallel_ready_range
end CWL.Geometry
