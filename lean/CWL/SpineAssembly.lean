import CWL.CornerOrder
import CWL.ExceptionGeometry
import CWL.PivotOrder
import Mathlib.Data.Fintype.Card
import CWL.PieceOrder
import CWL.RunSupport
import CWL.PhysicalPacking
import CWL.PhysicalLower
import CWL.GatedGood
import CWL.ProgramBase
import CWL.RealizedTransport
import CWL.ActualBad
import CWL.ProgramSource
import CWL.ArcMerge
import CWL.ProgramValid
import CWL.ExactInputs
import CWL.ReplayBudget
import CWL.TaggedTrace

/-! CornerRegular -/


noncomputable section
namespace CWL.Geometry
open CWL CW4 MvPolynomial

theorem pCross_atPoint {σ : Type} (w : σ → ℝ) (e f : PWire σ)
    (hd : eval w (pDen e f) ≠ 0) :
    (homOfCross e f).value w = crossPoint (e.evaluate w) (f.evaluate w) := by
  have hD : eval w (pDen e f) = crossDen (e.evaluate w) (f.evaluate w) := by
    simp [pDen,pCross,crossDen,cross,PWire.evaluate]
  have hN : eval w (pNum e f) = crossNum (e.evaluate w) (f.evaluate w) := by
    simp [pNum,pCross,subP2,crossNum,cross,PWire.evaluate]
  funext j
  simp only [HomPoint.value,homOfCross,map_add,map_mul,crossPoint,Wire.atParam_coord]
  rw [←hD,←hN]
  simp only [PWire.evaluate]
  field_simp [hd]; ring

theorem globalCarrier_mem (L d : ℕ) (i : Fin (2*d+1)) (w : Coord 2 L → ℝ) :
    (globalWire L d i).evaluate w ∈ actualCarriers w d :=
  List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩

/-- Endpoints of any legitimate chronological tagged maximal edge are either
true domain endpoint images or a transverse canonical crossing. Every such
endpoint is consequently covered by the short-fiber exception budget. -/
theorem physicalCorner_exception {L d : ℕ} (w : Coord 2 L → ℝ) (hd : d+1≤L)
    (q : CornerID (2*(d+1)+1)) (hq : eval w (physicalCorner w (d+1) q).den ≠ 0) :
    (physicalCorner w (d+1) q).value w ∈ geometricExceptions w d := by
  cases q with
  | inl i =>
    change (globalEnds (endpointMask w) (d+1) i).value w ∈ _
    rw [history_endpoint_value w _ hd i]
    fin_cases i
    · simpa [layerState] using (exception_endpoints w d).1
    · simpa [layerState] using (exception_endpoints w d).2
  | inr p =>
    obtain ⟨i,j⟩ := p
    change (homOfCross (globalWire L (d+1) i) (globalWire L (d+1) j)).value w ∈ _
    rw [pCross_atPoint w _ _ hq]
    exact exception_newCrossing (globalCarrier_mem ..) (globalCarrier_mem ..)

#print axioms physicalCorner_exception
end CWL.Geometry

/-! FiniteEdgeRank -/


/-! From a common edge-sign table to the uniform natural edge ranks required
by the block cut count. The finite sample set, rather than the set of all
edges, suffices even if an edge carries several retained samples. -/
noncomputable section
namespace CWL.Geometry
open Finset

def lowerRank {I G : Type} [Fintype I] (group : I → G) (lo : I → ℝ) (i : I) : ℕ := by
  classical
  exact (univ.filter (fun j => group j=group i ∧ lo j<lo i)).card

theorem lowerRank_eq {I G : Type} [Fintype I] {group : I → G} {lo : I → ℝ} {i j : I}
    (hg : group i=group j) (he : lo i=lo j) : lowerRank group lo i=lowerRank group lo j := by
  classical
  unfold lowerRank
  congr 1
  ext k
  simp [hg,he]

theorem lowerRank_strict {I G : Type} [Fintype I] {group : I → G} {lo : I → ℝ} {i j : I}
    (hg : group i=group j) (he : lo i<lo j) : lowerRank group lo i<lowerRank group lo j := by
  classical
  unfold lowerRank
  apply Finset.card_lt_card
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    obtain ⟨hm,hk'⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hm,hk'.1.trans hg,hk'.2.trans he⟩
  · intro hh
    have hm : i ∈ univ.filter (fun t => group t=group j ∧ lo t<lo j) :=
      mem_filter.mpr ⟨mem_univ _,hg,he⟩
    rw [← hh] at hm
    exact (lt_irrefl _ (mem_filter.mp hm).2.2)

theorem lowerRank_lt_iff {I G : Type} [Fintype I] {group : I → G} {lo : I → ℝ} {i j : I}
    (hg : group i=group j) : lowerRank group lo i<lowerRank group lo j ↔ lo i<lo j := by
  refine ⟨fun h => ?_,lowerRank_strict hg⟩
  rcases lt_trichotomy (lo i) (lo j) with hlt|he|hgt
  · exact hlt
  · exact False.elim ((ne_of_lt h) (lowerRank_eq hg he))
  · exact False.elim (lt_asymm h (lowerRank_strict hg.symm hgt))

theorem lowerRank_eq_iff {I G : Type} [Fintype I] {group : I → G} {lo : I → ℝ} {i j : I}
    (hg : group i=group j) : lowerRank group lo i=lowerRank group lo j ↔ lo i=lo j := by
  refine ⟨fun h => ?_,lowerRank_eq hg⟩
  rcases lt_trichotomy (lo i) (lo j) with hlt|he|hgt
  · exact False.elim ((ne_of_lt (lowerRank_strict hg hlt)) h)
  · exact he
  · exact False.elim ((ne_of_lt (lowerRank_strict hg.symm hgt)) h.symm)

def lowerEnd {A I : Type} (s t : A → I → ℝ) (a : A) (i : I) := min (s a i) (t a i)
def upperEnd {A I : Type} (s t : A → I → ℝ) (a : A) (i : I) := max (s a i) (t a i)

theorem lowerEnd_compare {A I : Type} (s t : A → I → ℝ) (a b : A) (i j : I)
    (h₁ : s a i < s a j ↔ s b i < s b j)
    (h₂ : s a i < t a j ↔ s b i < t b j)
    (h₃ : t a i < s a j ↔ t b i < s b j)
    (h₄ : t a i < t a j ↔ t b i < t b j) :
    lowerEnd s t a i < lowerEnd s t a j ↔ lowerEnd s t b i < lowerEnd s t b j := by
  simp only [lowerEnd,min_lt_iff,lt_min_iff,h₁,h₂,h₃,h₄]

/-- The nonempty model fibre is sufficient. For every shared group and edge,
the endpoint sign table fixes low-point ordering and orientation. Known
sample order within the oriented edge and disjoint open edge interiors give
the required separate and oriented properties of StepGeometry. -/
theorem finite_edge_layout {A I G E : Type} [Fintype I] {K : ℕ}
    (a₀ : A) (group : I → G) (edge : I → E) (pid : I → Fin K)
    (s t pos : A → I → ℝ)
    (sameEndpoint : ∀ a i j, group i=group j → edge i=edge j →
      s a i=s a j ∧ t a i=t a j)
    (inEdge : ∀ a i, pos a i ∈ Set.Ioo (lowerEnd s t a i) (upperEnd s t a i))
    (disj : ∀ a i j, group i=group j → edge i≠edge j →
      Disjoint (Set.Ioo (lowerEnd s t a i) (upperEnd s t a i))
        (Set.Ioo (lowerEnd s t a j) (upperEnd s t a j)))
    (stableLow : ∀ a i j, group i=group j →
      (lowerEnd s t a₀ i < lowerEnd s t a₀ j ↔ lowerEnd s t a i < lowerEnd s t a j))
    (stableDir : ∀ a i, (s a₀ i < t a₀ i ↔ s a i < t a i))
    (within : ∀ a i j, group i=group j → edge i=edge j → pid i<pid j →
      if s a i<t a i then pos a i<pos a j else pos a j<pos a i) :
    ∃ (rank : I → ℕ) (forward : G → ℕ → Bool),
      (∀ a i j, group i=group j → rank i<rank j → pos a i<pos a j) ∧
      (∀ a i j, group i=group j → rank i=rank j → pid i<pid j →
        if forward (group i) (rank i) then pos a i<pos a j else pos a j<pos a i) := by
  classical
  let lo := lowerEnd s t a₀
  let rank := lowerRank group lo
  let forward (g : G) (r : ℕ) : Bool :=
    decide (∃ i : I, group i=g ∧ rank i=r ∧ s a₀ i<t a₀ i)
  have lo_same {a i j} (hg : group i=group j) (he : edge i=edge j) :
      lowerEnd s t a i=lowerEnd s t a j := by
    obtain ⟨hs,ht⟩ := sameEndpoint a i j hg he
    simp [lowerEnd,hs,ht]
  have edge_same {i j} (hg : group i=group j) (hr : rank i=rank j) : edge i=edge j := by
    have he : lo i=lo j := (lowerRank_eq_iff hg).mp hr
    by_contra hne
    have h := disj a₀ i j hg hne
    have h₁ := sorted_interiors he.le h (inEdge a₀ i) (inEdge a₀ j)
    have h₂ := sorted_interiors he.ge h.symm (inEdge a₀ j) (inEdge a₀ i)
    exact lt_asymm h₁ h₂
  have hforward (i : I) : forward (group i) (rank i) = true ↔ s a₀ i<t a₀ i := by
    unfold forward
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨j,hg,hr,hlt⟩
      obtain ⟨hs,ht⟩ := sameEndpoint a₀ j i hg (edge_same hg hr)
      simpa [hs,ht] using hlt
    · exact fun h => ⟨i,rfl,rfl,h⟩
  refine ⟨rank,forward,?_,?_⟩
  · intro a i j hg hr
    have hlt : lowerEnd s t a₀ i<lowerEnd s t a₀ j := (lowerRank_lt_iff hg).mp hr
    have hne : edge i≠edge j := fun he => (ne_of_lt hlt) (lo_same hg he)
    exact sorted_interiors ((stableLow a i j hg).mp hlt).le (disj a i j hg hne)
      (inEdge a i) (inEdge a j)
  · intro a i j hg hr hp
    have hh := within a i j hg (edge_same hg hr) hp
    have ee : forward (group i) (rank i) = true ↔ s a i<t a i :=
      (hforward i).trans (stableDir a i)
    by_cases hf : forward (group i) (rank i) = true
    · have hv := ee.mp hf; simpa [hf,hv] using hh
    · have hv : ¬ s a i<t a i := fun e => hf (ee.mpr e); simpa [hf,hv] using hh

#print axioms lowerRank_lt_iff
#print axioms finite_edge_layout
end CWL.Geometry

/-! RunPresentation -/




/-! A finite geometric presentation of observed old-group samples. The
fields are actual retained input runs, their catalogue endpoint identifiers,
and elementary incidence relations. Neither sorted coordinates, sign-code
bounds, nor constancy of the ordering is a field. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set MvPolynomial

structure RunPresentation {A I E : Type} {L K : ℕ} (w : A → Coord 2 L → ℝ)
    (x : I → ℝ) (pid : I → Fin K) (s r : ℕ) (group : I → Fin r × Fin 2)
    (edge : I → E) where
  first : I → CornerID (2*(s+r)+1)
  last : I → CornerID (2*(s+r)+1)
  lo : A → I → ℝ
  hi : A → I → ℝ
  run : ∀ a i, GeoPiece (layerState (weights (w a)) (s+r)) (lo a i) (hi a i)
  traceSet : A → Set ℝ
  simple : ∀ a, NoReturn (layerState (weights (w a)) (s+r)) (traceSet a)
  incl : ∀ a i, (run a i).domain ⊆ traceSet a
  inRun : ∀ a i, x i ∈ (run a i).domain
  sharedRun : ∀ a i j, edge i=edge j → x j ∈ (run a i).domain
  orderedRuns : ∀ a i j, edge i ≠ edge j → hi a i ≤ lo a j ∨ hi a j ≤ lo a i
  labels : ∀ a i, recentLabel (realBlockMask (w a) (inputTwo (x i)) s) r = some (group i)
  ends : ∀ a i,
    layerState (weights (w a)) (s+r) (lo a i) = (physicalCorner (w a) (s+r) (first i)).value (w a) ∧
    layerState (weights (w a)) (s+r) (hi a i) = (physicalCorner (w a) (s+r) (last i)).value (w a)
  valid : ∀ a i, eval (w a) (physicalCorner (w a) (s+r) (first i)).den ≠ 0 ∧
    eval (w a) (physicalCorner (w a) (s+r) (last i)).den ≠ 0
  nontrivial : ∀ a i, layerState (weights (w a)) (s+r) (lo a i) ≠ layerState (weights (w a)) (s+r) (hi a i)
  sharedIDs : ∀ i j, edge i=edge j → first i=first j ∧ last i=last j
  chronological : ∀ i j, pid i < pid j → x i < x j
  distinct : ∀ a i j, pid i < pid j → layerState (weights (w a)) (s+r) (x i) ≠ layerState (weights (w a)) (s+r) (x j)
  regular : ∀ a i d, s+r=d+1 → layerState (weights (w a)) (d+1) (x i) ∉ geometricExceptions (w a) d

namespace RunPresentation
variable {A I E : Type} {L K s r : ℕ} {w : A → Coord 2 L → ℝ}
    {x : I → ℝ} {pid : I → Fin K} {group : I → Fin r × Fin 2} {edge : I → E}
variable (P : RunPresentation w x pid s r group edge)

def startPos (a : A) (i : I) := (physicalCorner (w a) (s+r) (P.first i)).value (w a) (pivot (blockWire (w a) s r (group i)))
def stopPos (a : A) (i : I) := (physicalCorner (w a) (s+r) (P.last i)).value (w a) (pivot (blockWire (w a) s r (group i)))
def pos (_P : RunPresentation w x pid s r group edge) (a : A) (i : I) := realizedPos (w a) (inputTwo (x i)) s r (group i)

theorem support (hs : s+r≤L) (a : A) (i : I) :
    ∀ t ∈ (P.run a i).domain, layerState (weights (w a)) (s+r) t ∈ range (blockWire (w a) s r (group i)).atParam :=
  (P.run a i).regular_label_run s r (group i) hs (P.nontrivial a i) (P.inRun a i) (P.regular a i) (P.labels a i)

theorem startPos_eq (a : A) (i : I) :
    P.startPos a i = layerState (weights (w a)) (s+r) (P.lo a i) (pivot (blockWire (w a) s r (group i))) :=
  congrFun (P.ends a i).1.symm _
theorem stopPos_eq (a : A) (i : I) :
    P.stopPos a i = layerState (weights (w a)) (s+r) (P.hi a i) (pivot (blockWire (w a) s r (group i))) :=
  congrFun (P.ends a i).2.symm _

theorem projected_ne (hs : s+r≤L) (a : A) (i : I) : P.startPos a i ≠ P.stopPos a i := by
  rw [P.startPos_eq,P.stopPos_eq]
  intro h
  exact P.nontrivial a i (pivot_separates _ (P.support hs a i _ (P.run a i).first)
    (P.support hs a i _ (P.run a i).last) h)

theorem interior (hs : s+r≤L) (a : A) (i : I) :
    P.pos a i ∈ intervalInterior (P.startPos a i) (P.stopPos a i) := by
  let d := s+r-1
  have hr := (group i).1.isLt
  have ed : s+r=d+1 := by dsimp [d];omega
  have av := P.regular a i d ed
  have neq (q : CornerID (2*(s+r)+1)) (hv : eval (w a) (physicalCorner (w a) (s+r) q).den≠0) :
      layerState (weights (w a)) (s+r) (x i) ≠ (physicalCorner (w a) (s+r) q).value (w a) := by
    intro h
    apply av; rw [←ed,h]
    have gen (n : ℕ) (e : n=d+1) (k : CornerID (2*n+1))
        (v : eval (w a) (physicalCorner (w a) n k).den≠0) :
        (physicalCorner (w a) n k).value (w a) ∈ geometricExceptions (w a) d := by
      subst n; exact physicalCorner_exception _ (by omega) k v
    exact gen _ ed q hv
  have a₁ := neq _ (P.valid a i).1
  have a₂ := neq _ (P.valid a i).2
  rw [P.startPos_eq,P.stopPos_eq]
  exact (P.run a i).proj_interior _
    (by simpa only [←P.startPos_eq,←P.stopPos_eq] using P.projected_ne hs a i)
    (P.inRun a i) (fun e => a₁ (e.symm.trans (P.ends a i).1))
    (fun e => a₂ (e.trans (P.ends a i).2))

theorem disjoint (hs : s+r≤L) (a : A) (i j : I) (g : group i=group j) (h : edge i≠edge j) :
    Disjoint (intervalInterior (P.startPos a i) (P.stopPos a i)) (intervalInterior (P.startPos a j) (P.stopPos a j)) := by
  rw [P.startPos_eq,P.stopPos_eq,P.startPos_eq,P.stopPos_eq,←g]
  have h₁ := P.support hs a i
  have h₂ := P.support hs a j
  rw [←g] at h₂
  rcases P.orderedRuns a i j h with hp|hp
  · exact (P.run a i).disjoint_projections (P.run a j) _ (P.simple a) (P.incl a i) (P.incl a j)
      hp _ h₁ h₂
  · exact ((P.run a j).disjoint_projections (P.run a i) _ (P.simple a) (P.incl a j) (P.incl a i)
      hp _ h₂ h₁).symm

theorem within (hs : s+r≤L) (a : A) (i j : I) (g : group i=group j) (e : edge i=edge j) (lt : pid i<pid j) :
    if P.startPos a i<P.stopPos a i then P.pos a i<P.pos a j else P.pos a j<P.pos a i := by
  have h := (P.run a i).proj_order (pivot (blockWire (w a) s r (group i)))
    (by simpa only [←P.startPos_eq,←P.stopPos_eq] using P.projected_ne hs a i)
    (P.inRun a i) (P.sharedRun a i j e) (P.chronological i j lt).le (P.distinct a i j lt)
  simpa only [P.startPos_eq,P.stopPos_eq,pos,realizedPos,layerState,←g] using h

theorem rank_data [Fintype I] (hs : s+r≤L) (base : A) (frame : ∀ a, historyCode (w base)=historyCode (w a)) :
    ∃ (rank : I → ℕ) (forward : (Fin r × Fin 2) → ℕ → Bool),
      (∀ a i j, group i=group j → rank i<rank j → P.pos a i<P.pos a j) ∧
      (∀ a i j, group i=group j → rank i=rank j → pid i<pid j →
        if forward (group i) (rank i) then P.pos a i<P.pos a j else P.pos a j<P.pos a i) := by
  apply finite_edge_layout base group edge pid P.startPos P.stopPos P.pos
  · intro a i j g e
    obtain ⟨p,q⟩ := P.sharedIDs i j e
    simp [startPos,stopPos,p,q,g]
  · exact P.interior hs
  · exact P.disjoint hs
  · intro a i j g
    apply lowerEnd_compare
    · simp only [startPos,stopPos,←g]
      exact (label_corner_order (frame a) s r hs (P.first i) (P.first j) (group i) (P.valid base i).1 (P.valid base j).1).1
    · simp only [startPos,stopPos,←g]
      exact (label_corner_order (frame a) s r hs (P.first i) (P.last j) (group i) (P.valid base i).1 (P.valid base j).2).1
    · simp only [startPos,stopPos,←g]
      exact (label_corner_order (frame a) s r hs (P.last i) (P.first j) (group i) (P.valid base i).2 (P.valid base j).1).1
    · simp only [startPos,stopPos,←g]
      exact (label_corner_order (frame a) s r hs (P.last i) (P.last j) (group i) (P.valid base i).2 (P.valid base j).2).1
  · intro a i
    exact (label_corner_order (frame a) s r hs _ _ _ (P.valid base i).1 (P.valid base i).2).1
  · exact P.within hs

end RunPresentation
#print axioms RunPresentation.rank_data
end CWL.Geometry

/-! PresentedLayout -/


noncomputable section
namespace CWL.Geometry
open CWL

abbrev FrameFiber {A I E : Type} {L : ℕ} (w : A → Coord 2 L → ℝ) {x : I → ℝ}
    (F : EdgeTransport (E:=E) (fun a => historyCode (w a)) w x)
    (s r : ℕ) (h : EndpointMask L × (HistoryIndex L × Bool → Bool)) (v : StateBook I E r) :=
  {a : A // HistGeo F s r h v a}

abbrev PresentationAt {A I E : Type} {L K : ℕ} (w : A → Coord 2 L → ℝ) {x : I → ℝ}
    (pid : I → Fin K) (F : EdgeTransport (E:=E) (fun a => historyCode (w a)) w x)
    (s r : ℕ) (h : EndpointMask L × (HistoryIndex L × Bool → Bool)) (v : StateBook I E r) :=
  RunPresentation (fun a : FrameFiber w F s r h v => w a.val)
    (fun i : {i // oldIn v i} => x i.val)
    (fun i : {i // oldIn v i} => pid i.val) s r (storedLabel v)
    (fun i : {i // oldIn v i} => v.2 i.val)

theorem layout_from_presentation {A I E : Type} [Fintype I] {L K : ℕ} (w : A → Coord 2 L → ℝ)
    {x : I → ℝ} (pid : I → Fin K) (F : EdgeTransport (E:=E) (fun a => historyCode (w a)) w x)
    (s r : ℕ) (hd : s+r≤L) (h : EndpointMask L × (HistoryIndex L × Bool → Bool))
    (v : StateBook I E r) (base : FrameFiber w F s r h v) (P : PresentationAt w pid F s r h v) :
    Nonempty (LayoutAt pid F s r h v) := by
  classical
  obtain ⟨rank,fwd,sep,ori⟩ := P.rank_data hd base
    (fun a => base.property.1.trans a.property.1.symm)
  exact ⟨⟨rank,fwd,(fun a ha i j => sep ⟨a,ha⟩ i j),(fun a ha i j => ori ⟨a,ha⟩ i j)⟩⟩

/-- The still-geometric construction may choose a chronological frame per
actual network; the only per-history cross-network requirement is that
corner IDs and seed/transport are shared. True segment orientation and 
disjointness are consequences of the preceding geometry lemmas. -/
def PresentedGeometry (G : ParamGood) : Prop :=
  ∀ L K : ℕ, 0<L → 0<K → ∀ ε : ℝ, 0<ε → ∀ x : Fin K → ℝ,
    (∀ i, x i ∈ CW4.seg) → StrictMono x → ∀ s : Finset (Fin K),
    ∃ (E : Type) (F : EdgeTransport (E:=E)
      (fun a : ModelOn G L ε x s => historyCode a.val) Subtype.val (fun i : ↥sᶜ => x i)),
      ∀ j r, j+r<L → ∀ h v, (∃ a, HistGeo F j r h v a) →
        Nonempty (PresentationAt Subtype.val (fun i : ↥sᶜ => i.val) F j r h v)

theorem presented_is_physical (G : ParamGood) (present : PresentedGeometry G) :
    PhysicalGeometry G := by
  intro L K hL hK ε he x hx ho s
  obtain ⟨E,F,p⟩ := present L K hL hK ε he x hx ho s
  refine ⟨E,F,?_⟩
  intro j r hd h v hv
  obtain ⟨P⟩ := p j r hd h v hv
  obtain ⟨a,ha⟩ := hv
  exact layout_from_presentation _ _ F j r hd.le h v ⟨a,ha⟩ P

#print axioms presented_is_physical
end CWL.Geometry

/-! ReplayTarget -/



/-! One actual witnessed chronological trace must be used for the interval
estimate AND the mask decoding, rather than unrelated existential choices. -/
noncomputable section
namespace CWL.Geometry
open CWL

def CoherentReplay : Prop :=
  ∃ (R : ℕ) (F : ∀ L (w : Coord 2 L → ℝ), DistinctEnds w → TraceFamily (weights w) L R),
    PresentedGeometry (gatedGood R F)

/-- A conditional reduction, not the main `CWL.relu_width_two` theorem. -/
theorem lower_of_shared_trace (hw : WarrenBound) (replay : CoherentReplay) :
    ∃ c : ℝ, 0<c ∧ ∀ L : ℕ, 1≤L →
      ∃ f : ℝ → ℝ, CW4.UnitC2 f ∧ ∀ n : CW4.Net 0 1 1,
        CW4.BoundWidth 2 n → n.depth≤L →
          ∃ x ∈ CW4.seg, c/(L:ℝ)^((7:ℝ)/2) ≤ |BPack.scalar n x-f x| := by
  obtain ⟨R,F,h⟩ := replay
  exact lower_from_physical hw (gatedGood R F)
    ⟨16*R,pull_badIntervals _ _ (gatedGood_badIntervals R F)⟩ (presented_is_physical _ h)

#print axioms lower_of_shared_trace
end CWL.Geometry

/-! SeedPhysical -/


/-! The actual finite program's indicial outputs, not abstract geometry
clocks, determine the `EdgeTransport` required by the entropy compiler. -/
noncomputable section
namespace CWL.Geometry
open CWL

def ternaryDigit : GateSign → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

def primitiveID (edge : ℕ) (m : Mask2) : ℕ :=
  9*edge + 3*ternaryDigit (m 0) + ternaryDigit (m 1)

theorem layer_origins_distinct {L : ℕ} (w : Coord 2 L → ℝ) (d : ℕ) :
    ((layerSeeds w d).map NextSeed.origin).Nodup := by
  cases d with
  | zero => simp [layerSeeds]
  | succ d => exact seed_origins_nodup .. 

private theorem eq_of_unique_image {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup)
    {x y : α} (hx : x∈l) (hy : y∈l) (e : f x=f y) : x=y := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    have q := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with hz|hx <;> rcases List.mem_cons.mp hy with hw|hy
    · exact hz.trans hw.symm
    · subst x; exact False.elim (q.1 (List.mem_map.mpr ⟨y,hy,e.symm⟩))
    · subst y; exact False.elim (q.1 (List.mem_map.mpr ⟨x,hx,e⟩))
    · exact ih q.2 hx hy

theorem chosen_seed_same {L : ℕ} {u v : Coord 2 L → ℝ} (eq : historyCode u = historyCode v)
    (hu : ∀ d<L, SeedValidity u d) (hv : ∀ d<L, SeedValidity v d) (d : ℕ) (hd : d≤L)
    {e f : NextSeed (2*d+1)} (he : e∈layerSeeds u d) (hf : f∈layerSeeds v d)
    (same : e.origin=f.origin) : e=f := by
  have h := (program_history_identifies eq hu hv).1 d hd
  exact eq_of_unique_image NextSeed.origin _ (layer_origins_distinct v d) (h ▸ he) hf same

def EdgeTransport.of_program {A I : Type} {L : ℕ} (w : A → Coord 2 L → ℝ) (x : I → ℝ)
    (owner : A → ℕ → I → ℕ) (start : ∀ a i, owner a 0 i=0)
    (valid : ∀ a d, d<L → SeedValidity (w a) d)
    (comesFrom : ∀ a d, d<L → ∀ i,
      some (owner a (d+1) i) = cellTable (w a) d
        (primitiveID (owner a d i) (actualGateMask (w a) (inputTwo (x i)) d))) :
    EdgeTransport (E:=ℕ) (fun a => historyCode (w a)) w x := by
  apply EdgeTransport.of_realized _ _ _ owner (fun _ _ => 0) start
  intro a b d hd i j hh he hm
  apply Option.some.inj
  rw [comesFrom a d hd, comesFrom b d hd, (program_history_identifies hh (valid a) (valid b)).2 d hd, he, hm]

#print axioms EdgeTransport.of_program
#print axioms chosen_seed_same
end CWL.Geometry

/-! LiveSpine -/



/-! Per-array execution interface. It contains no sample-grid constants,
Warren comparisons, order ranks, mask representation count, or assumption
that two separately chosen model representatives have equal data. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set MvPolynomial

structure SpineRun {L : ℕ} (w : Coord 2 L → ℝ) (d : ℕ) (usedId : ℕ) (K : Set ℝ) where
  tag : NextSeed (2*d+1)
  listed : tag ∈ layerSeeds w d
  id_eq : tag.origin=usedId
  lo : ℝ
  hi : ℝ
  piece : GeoPiece (layerState (weights w) d) lo hi
  included : piece.domain ⊆ K
  firstValue : layerState (weights w) d lo = (physicalCorner w d tag.first).value w
  lastValue : layerState (weights w) d hi = (physicalCorner w d tag.last).value w
  positive : layerState (weights w) d lo ≠ layerState (weights w) d hi

structure LiveSpine {L : ℕ} (w : Coord 2 L → ℝ) where
  trace : PhysicalTrace w L
  owner : ℕ → ℝ → ℕ
  start : ∀ x, traceGood trace.family x → owner 0 x=0
  valid : ∀ d<L, SeedValidity w d
  transport : ∀ d<L, ∀ x, traceGood trace.family x →
    some (owner (d+1) x) = cellTable w d (primitiveID (owner d x) (actualGateMask w (inputTwo x) d))
  run : ∀ d, (hd : d<L) → (e : {i // ∃ x, traceGood trace.family x ∧ owner d x=i}) →
    SpineRun w d e.val (trace.family.retained d)
  member : ∀ d (hd : d<L) x (hx : traceGood trace.family x),
    x ∈ (run d hd ⟨owner d x,x,hx,rfl⟩).piece.domain
  ordered : ∀ d (hd : d<L) i j, i≠j →
    (run d hd i).hi ≤ (run d hd j).lo ∨ (run d hd j).hi ≤ (run d hd i).lo

namespace LiveSpine

/-- A depth-zero physical frame needs no program transition or occupied
run. This disposes of zero-length quantifiers in the global family. -/
def zero (w : Coord 2 0 → ℝ) (h : DistinctEnds w) : LiveSpine w where
  trace := chosenPhysicalTrace 0 w h
  owner := fun _ _ => 0
  start := fun _ _ => rfl
  valid := fun _ hd => (Nat.not_lt_zero _ hd).elim
  transport := fun _ hd => (Nat.not_lt_zero _ hd).elim
  run := fun _ hd => (Nat.not_lt_zero _ hd).elim
  member := fun _ hd => (Nat.not_lt_zero _ hd).elim
  ordered := fun _ hd => (Nat.not_lt_zero _ hd).elim

variable {L d : ℕ} {w : Coord 2 L → ℝ} (S : LiveSpine w)
def runAt (hd : d<L) (x : ℝ) (hx : traceGood S.trace.family x) :
    SpineRun w d (S.owner d x) (S.trace.family.retained d) :=
  S.run d hd ⟨S.owner d x,x,hx,rfl⟩

theorem common_member (hd : d<L) (x y : ℝ) (hx : traceGood S.trace.family x)
    (hy : traceGood S.trace.family y) (eq : S.owner d x=S.owner d y) :
    y∈(S.runAt hd x hx).piece.domain := by
  let a : {i // ∃ x, traceGood S.trace.family x ∧ S.owner d x=i} := ⟨S.owner d x,x,hx,rfl⟩
  let b : {i // ∃ x, traceGood S.trace.family x ∧ S.owner d x=i} := ⟨S.owner d y,y,hy,rfl⟩
  have same : a=b := Subtype.ext eq
  change y∈(S.run d hd a).piece.domain
  rw [same]
  exact S.member d hd y hy

theorem common_tag {w' : Coord 2 L → ℝ} (S' : LiveSpine w') (hd : d<L)
    (eq : historyCode w=historyCode w') (x y : ℝ) (hx : traceGood S.trace.family x)
    (hy : traceGood S'.trace.family y) (owner : S.owner d x=S'.owner d y) :
    (S.runAt hd x hx).tag=(S'.runAt hd y hy).tag :=
  chosen_seed_same eq S.valid S'.valid d hd.le (S.runAt hd x hx).listed (S'.runAt hd y hy).listed
    ((S.runAt hd x hx).id_eq.trans (owner.trans (S'.runAt hd y hy).id_eq.symm))

theorem disjoint_domains (hd : d<L) (x y : ℝ) (hx : traceGood S.trace.family x)
    (hy : traceGood S.trace.family y) (ne : S.owner d x≠S.owner d y) :
    (S.runAt hd x hx).hi ≤ (S.runAt hd y hy).lo ∨ (S.runAt hd y hy).hi ≤ (S.runAt hd x hx).lo :=
  S.ordered d hd _ _ (fun h => ne (congrArg Subtype.val h))

theorem valid_ends (hd : d<L) (x : ℝ) (hx : traceGood S.trace.family x) :
    let t := (S.runAt hd x hx).tag
    eval w (physicalCorner w d t.first).den≠0 ∧ eval w (physicalCorner w d t.last).den≠0 := by
  let t := (S.runAt hd x hx).tag
  have q := S.valid d hd t (S.runAt hd x hx).listed
  have h₁ := (q t.first (by simp)).1
  have h₂ := (q t.last (by simp)).1
  simpa only [seedAt_asSeed,physicalCorner,t] using And.intro h₁ h₂

end LiveSpine
end CWL.Geometry

/-! FromSpine -/


/-! Turning a coherent per-array, per-input trace into model-uniform small
geometry for any retained sample subset. Empty retained grids and singular
networks are included; no free grid-wise choice of edge identifiers. -/
noncomputable section
namespace CWL.Geometry
open CWL

def spindle {A I : Type} {L : ℕ} (w : A → Coord 2 L → ℝ) (x : I → ℝ)
    (T : ∀ a, LiveSpine (w a)) (good : ∀ a i, traceGood (T a).trace.family (x i)) :
    EdgeTransport (E:=ℕ) (fun a => historyCode (w a)) w x :=
  EdgeTransport.of_program w x (fun a d i => (T a).owner d (x i))
    (fun a i => (T a).start _ (good a i)) (fun a => (T a).valid)
    (fun a d hd i => (T a).transport d hd _ (good a i))

theorem spindle_edge {A I : Type} {L : ℕ} (w : A → Coord 2 L → ℝ) (x : I → ℝ)
    (T : ∀ a, LiveSpine (w a)) (good : ∀ a i, traceGood (T a).trace.family (x i))
    (a : A) (d : ℕ) (i : I) : (spindle w x T good).edge a d i=(T a).owner d (x i) := rfl

theorem presentation_of_spine {A I : Type} {L K : ℕ} (w : A → Coord 2 L → ℝ) (x : I → ℝ)
    (pid : I → Fin K) (order_x : ∀ i j, pid i<pid j → x i<x j)
    (T : ∀ a, LiveSpine (w a)) (good : ∀ a i, traceGood (T a).trace.family (x i))
    (s r : ℕ) (hd : s+r<L) (h : EndpointMask L × (HistoryIndex L × Bool → Bool))
    (v : StateBook I ℕ r) (base : FrameFiber w (spindle w x T good) s r h v) :
    Nonempty (PresentationAt w pid (spindle w x T good) s r h v) := by
  let F := spindle w x T good
  let M := FrameFiber w F s r h v
  let J := {i // oldIn v i}
  let data (a : M) (i : J) := (T a.val).runAt hd (x i.val) (good a.val i.val)
  have own (a : M) (i : I) : some ((T a.val).owner (s+r) (x i))=v.2 i :=
    congrFun (congrArg Prod.snd a.property.2) i
  have sameOwner (a b : M) (i j : J) (eq : v.2 i.val=v.2 j.val) :
      (T a.val).owner (s+r) (x i.val)=(T b.val).owner (s+r) (x j.val) :=
    Option.some.inj ((own a i.val).trans (eq.trans (own b j.val).symm))
  have sameTag (a b : M) (i j : J) (eq : v.2 i.val=v.2 j.val) :
      (data a i).tag=(data b j).tag :=
    (T a.val).common_tag (T b.val) hd (a.property.1.trans b.property.1.symm) _ _
      (good _ _) (good _ _) (sameOwner a b i j eq)
  refine ⟨{
    first := fun i => (data base i).tag.first
    last := fun i => (data base i).tag.last
    lo := fun a i => (data a i).lo
    hi := fun a i => (data a i).hi
    run := fun a i => (data a i).piece
    traceSet := fun a => (T a.val).trace.family.retained (s+r)
    simple := fun a => (T a.val).trace.simple _ hd.le
    incl := fun a i => (data a i).included
    inRun := fun a i => (T a.val).member _ hd _ (good a.val i.val)
    sharedRun := fun a i j e => (T a.val).common_member hd _ _ (good _ _) (good _ _) (sameOwner a a i j e)
    orderedRuns := ?_
    labels := ?_
    ends := ?_
    valid := ?_
    nontrivial := fun a i => (data a i).positive
    sharedIDs := fun i j eq => ⟨congrArg NextSeed.first (sameTag base base i j eq),
                                 congrArg NextSeed.last (sameTag base base i j eq)⟩
    chronological := fun i j => order_x i.val j.val
    distinct := ?_
    regular := fun a i d eq => (T a.val).trace.avoids d (by omega) _ (good _ _) }⟩
  · intro a i j e
    apply (T a.val).disjoint_domains hd _ _ (good _ _) (good _ _)
    intro n; apply e; exact (own a i.val).symm.trans ((congrArg some n).trans (own a j.val))
  · intro a i
    exact (groupsFromRecord_true w x s (windowEdges F s) a.val v a.property.2 i.val).trans
      (Option.some_get i.property).symm
  · intro a i
    rw [←sameTag a base i i rfl]
    exact ⟨(data a i).firstValue,(data a i).lastValue⟩
  · intro a i
    rw [←sameTag a base i i rfl]
    exact (T a.val).valid_ends hd _ (good a.val i.val)
  · intro a i j lt eq
    exact (order_x i.val j.val lt).ne (traceGood_injective (T a.val).trace.family (s+r) hd.le
      (good a.val i.val) (good a.val j.val) eq)

theorem geometry_of_spines (T : ∀ L (w : Coord 2 L → ℝ), DistinctEnds w → LiveSpine w) :
    let G := gatedGood 100 (fun L w h => (T L w h).trace.family)
    PhysicalGeometry G := by
  classical
  dsimp only
  let G := gatedGood 100 (fun L w h => (T L w h).trace.family)
  intro L K hL hK ε he x hx hmono s
  let I := ↥sᶜ
  let A := ModelOn G L ε x s
  let X (i : I) := x i.val
  let w (a : A) := a.val
  by_cases hi : Nonempty I
  · let i0 : I := Classical.choice hi
    have ends (a : A) : DistinctEnds (w a) := (a.property i0).choose
    let S (a : A) := T L (w a) (ends a)
    have hg (a : A) (i : I) : traceGood (S a).trace.family (X i) := by
      obtain ⟨hD,hg⟩ := a.property i
      exact hg
    refine ⟨ℕ,spindle w X S hg,?_⟩
    intro d r hd h v hbase
    obtain ⟨b,hb⟩ := hbase
    let base : FrameFiber w (spindle w X S hg) d r h v := ⟨b,hb⟩
    obtain ⟨P⟩ := presentation_of_spine w X (fun i : I => i.val) (fun _ _ e => hmono e) S hg d r hd h v base
    exact layout_from_presentation w _ _ d r hd.le h v base P
  · haveI : IsEmpty I := ⟨fun i => hi ⟨i⟩⟩
    let F : EdgeTransport (E:=ℕ) (fun a : A => historyCode (w a)) w X :=
      ⟨fun _ _ _ => 0, fun _ _ => 0, fun _ _ _ _ => some 0,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
    refine ⟨ℕ,F,?_⟩
    intro d r hd h v hb
    exact ⟨⟨fun i => isEmptyElim i.val,fun _ _ => false,
      fun _ _ i => isEmptyElim i.val,fun _ _ i => isEmptyElim i.val⟩⟩

theorem lower_from_spines (hw : WarrenBound)
    (T : ∀ L (w : Coord 2 L → ℝ), DistinctEnds w → LiveSpine w) :
    ∃ c : ℝ, 0<c ∧ ∀ L : ℕ, 1≤L →
      ∃ f : ℝ → ℝ, CW4.UnitC2 f ∧ ∀ n : CW4.Net 0 1 1,
        CW4.BoundWidth 2 n → n.depth≤L →
          ∃ x ∈ CW4.seg, c/(L:ℝ)^((7:ℝ)/2) ≤ |BPack.scalar n x-f x| :=
  lower_from_physical hw _ ⟨1600,pull_badIntervals _ _ (gatedGood_badIntervals 100 _)⟩ (geometry_of_spines T)

#print axioms geometry_of_spines
#print axioms lower_from_spines
end CWL.Geometry

/-! SpinePrefix -/

/-! Choose no geometric IDs as a function of the retained sample set.
The full numerical parameter array fixes the owner recursively; the default
case of the total recursion is never used on a certified survivor.
Every successful one-layer chronological execution is attached to all the
previous layers by restricting the old good set, not by choosing new runs. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

def canonicalOwner {L : ℕ} (w : Coord 2 L → ℝ) : ℕ → ℝ → ℕ
  | 0,_ => 0
  | d+1,x => (cellTable w d (primitiveID (canonicalOwner w d x)
      (actualGateMask w (inputTwo x) d))).getD 0

def ownerCell {L : ℕ} (w : Coord 2 L → ℝ) (d : ℕ) (x : ℝ) :=
  cellTable w d (primitiveID (canonicalOwner w d x) (actualGateMask w (inputTwo x) d))

theorem owner_of_cell {L d n : ℕ} {w : Coord 2 L → ℝ} {x : ℝ} (h : ownerCell w d x = some n) :
    canonicalOwner w (d+1) x=n := by change (ownerCell w d x).getD 0=n; rw [h]; rfl

/-- A raw cropped positive input piece on a surviving original sample
therefore identifies its actual current group, without inverting primitive
IDs or assuming that the sorted input order is determined by signs alone. -/
theorem ownerCell_sound {L d : ℕ} {w : Coord 2 L → ℝ} {x : ℝ}
    (h : (ownerCell w d x).isSome) :
    some (canonicalOwner w (d+1) x)=ownerCell w d x := by
  cases hc : ownerCell w d x with
  | none => simp [hc] at h
  | some n => rw [owner_of_cell hc]

abbrev Occupied (owner : ℝ → ℕ) (good : ℝ → Prop) :=
  {i // ∃ x, good x ∧ owner x=i}

/-- True final-stage geometric data, on original input parameters. -/
structure StageRuns {L : ℕ} (w : Coord 2 L → ℝ) (d : ℕ) (K : Set ℝ) (G : ℝ → Prop) where
  run : ∀ e : Occupied (canonicalOwner w d) G, SpineRun w d e.val K
  member : ∀ x (hx : G x), x ∈ (run ⟨canonicalOwner w d x,x,hx,rfl⟩).piece.domain
  ordered : ∀ i j, i≠j → (run i).hi ≤ (run j).lo ∨ (run j).hi ≤ (run i).lo

def StageRuns.restrict {L d : ℕ} {w : Coord 2 L → ℝ} {K K' : Set ℝ} {G H : ℝ → Prop}
    (S : StageRuns w d K G) (e : K'=K) (hg : ∀ x,H x→G x) : StageRuns w d K' H := by
  subst K'
  let lift (i : Occupied (canonicalOwner w d) H) : Occupied (canonicalOwner w d) G :=
    ⟨i.val,by obtain ⟨x,h,h'⟩ := i.property; exact ⟨x,hg x h,h'⟩⟩
  exact {
    run := fun i => S.run (lift i)
    member := fun x h => S.member x (hg x h)
    ordered := fun i j ne => S.ordered (lift i) (lift j)
      (fun e => ne (Subtype.ext (congrArg (fun t : Occupied (canonicalOwner w d) G => t.val) e))) }

/-- Prefixes keep the *same original weights* even when their reached
depth grows. The final bad predicate shrinks as new intervals are erased. -/
structure SpinePrefix {L : ℕ} (w : Coord 2 L → ℝ) (j : ℕ) where
  physical : PhysicalTrace w j
  stored : ∀ d, d≤j → StageRuns w d (physical.family.retained d) (traceGood physical.family)
  cell : ∀ d, d<j → ∀ x, traceGood physical.family x → (ownerCell w d x).isSome

/-- Extend all the previous genuine runs to the *same* new physical trace.
It is enough to give one new set of true maximal pieces; older domain
certificates are transported only by literal set equality. -/
def SpinePrefix.attach {L j : ℕ} {w : Coord 2 L → ℝ} (P : SpinePrefix w j)
    (T : PhysicalTrace w (j+1))
    (past : ∀ d≤j,T.family.retained d=P.physical.family.retained d)
    (good : ∀ x,traceGood T.family x → traceGood P.physical.family x)
    (next : StageRuns w (j+1) (T.family.retained (j+1)) (traceGood T.family))
    (actualCell : ∀ x,traceGood T.family x → (ownerCell w j x).isSome) :
    SpinePrefix w (j+1) where
  physical := T
  stored := by
    intro d hd
    by_cases eq : d=j+1
    · subst d; exact next
    · have hj : d≤j := by omega
      exact (P.stored d hj).restrict (past d hj) good
  cell := by
    intro d hd
    by_cases eq : d=j
    · subst d; exact actualCell
    · exact fun x hx => P.cell d (by omega) x (good x hx)

def SpinePrefix.finish {L : ℕ} {w : Coord 2 L → ℝ} (P : SpinePrefix w L)
    (valid : ∀ d<L,SeedValidity w d) : LiveSpine w where
  trace := P.physical
  owner := canonicalOwner w
  start := fun _ _ => rfl
  valid := valid
  transport := fun d hd x hx => ownerCell_sound (P.cell d hd x hx)
  run := fun d hd => (P.stored d hd.le).run
  member := fun d hd => (P.stored d hd.le).member
  ordered := fun d hd => (P.stored d hd.le).ordered

/-- The induction is parametric in any deeper stage-specific physical
certificate needed to realize the next layer's complete prescribed inputs.
It never chooses a fresh earlier stage after the trace has been extended. -/
theorem iterate_prefix {L : ℕ} {w : Coord 2 L → ℝ}
    (Aux : ∀ j,SpinePrefix w j → Type)
    (zero : ∃ P : SpinePrefix w 0,Nonempty (Aux 0 P))
    (step : ∀ j<L,∀ P : SpinePrefix w j,Aux j P →
      ∃ Q : SpinePrefix w (j+1),Nonempty (Aux (j+1) Q))
    (valid : ∀ d<L,SeedValidity w d) : Nonempty (LiveSpine w) := by
  have H (j : ℕ) (hj : j≤L) : ∃ P : SpinePrefix w j, Nonempty (Aux j P) := by
    induction j with
    | zero => exact zero
    | succ j ih =>
      obtain ⟨P,⟨p⟩⟩ := ih (by omega)
      exact step j (by omega) P p
  obtain ⟨P,_⟩ := H L le_rfl
  exact ⟨P.finish valid⟩

#print axioms SpinePrefix.finish
#print axioms iterate_prefix
end CWL.Geometry

/-! SpineInitial -/

/-! Genuine initial one-dimensional input spine. This uses the existing
scalar network evaluation, and no regularity or endpoint assumption. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

def inputGeoPiece (W : ℕ → Row 2) : GeoPiece (layerState W 0) 0 1 where
  domain := seg
  compact := isCompact_Icc
  ordered := Subset.rfl
  first := by simp [seg]
  last := by simp [seg]
  τ := id
  base := 0
  dir := fun j => if j=0 then 1 else 0
  mono := monotone_id.monotoneOn _
  filled := by
    intro a ha b hb hab t ht
    exact ⟨t,⟨⟨ha.1.trans ht.1,ht.2.trans hb.2⟩,ht⟩,rfl⟩
  affine := by
    intro x hx
    funext i
    by_cases h : i=0 <;> simp [layerState,run,inputTwo,h,Pi.add_apply,Pi.smul_apply]

def SpineRun.initial {L : ℕ} (w : Coord 2 L→ℝ) : SpineRun w 0 0 seg where
  tag := initSeed
  listed := by simp [layerSeeds]
  id_eq := rfl
  lo := 0
  hi := 1
  piece := inputGeoPiece _
  included := Subset.rfl
  firstValue := by
    change layerState (weights w) 0 0 = (globalEnds (endpointMask w) 0 0).value w
    simpa [layerState] using (history_endpoint_value w 0 (Nat.zero_le _) 0).symm
  lastValue := by
    change layerState (weights w) 0 1 = (globalEnds (endpointMask w) 0 1).value w
    simpa [layerState] using (history_endpoint_value w 0 (Nat.zero_le _) 1).symm
  positive := by
    intro e; have q := congrFun e (0:Fin 2); norm_num [layerState,run,inputTwo] at q

def SpineRun.initialAt {L i : ℕ} (w : Coord 2 L→ℝ) (h : i=0) : SpineRun w 0 i seg :=
  { SpineRun.initial w with id_eq := h.symm }

theorem StageRuns.initial {L : ℕ} (w : Coord 2 L→ℝ) (G : ℝ → Prop) (hseg : ∀ x, G x → x∈seg) :
    Nonempty (StageRuns w 0 seg G) := by
  have eq (e : Occupied (canonicalOwner w 0) G) : e.val=0 := by
    obtain ⟨x,h,he⟩ := e.property
    exact he.symm
  refine ⟨{
    run := fun e => SpineRun.initialAt w (eq e)
    member := hseg
    ordered := fun i j ne => False.elim (ne (Subtype.ext ((eq i).trans (eq j).symm)))
  }⟩

def PhysicalTrace.initial {L : ℕ} (w : Coord 2 L→ℝ) : PhysicalTrace w 0 where
  family := TraceFamily.zero _ _
  chains := by
    intro k hk; have h : k=0 := by omega
    subst k; exact ⟨1,by omega,initialGeoChain _⟩
  simple := by
    intro k hk; have h : k=0 := by omega
    subst k
    intro a b x ha hb hx hax hxb hab
    have e : a=b := by simpa [layerState,run,inputTwo] using congrFun hab (0 : Fin 2)
    have f : x=a := le_antisymm (e.symm ▸ hxb) hax
    rw [f]
  avoids := by simp

def SpinePrefix.initial {L : ℕ} (w : Coord 2 L→ℝ) : SpinePrefix w 0 where
  physical := PhysicalTrace.initial w
  stored := by
    intro d hd; have h : d=0 := by omega
    subst d; exact Classical.choice (StageRuns.initial w _ (fun x hx => hx.1))
  cell := by intro d hd; omega

#print axioms SpinePrefix.initial
end CWL.Geometry

/-! SpineOwnerSource -/


/-! Closure of the local owner and support obligation once a retained
original parameter is located in its surviving positive tagged raw record.
No origin inverse on stationary primitives is required. -/
noncomputable section
namespace CWL.Geometry
open CWL Set

abbrev actualStack {L : ℕ} (w : Coord 2 L→ℝ) (d : ℕ) :=
  programStack L d (endpointMask w) w (layerSeeds w d)

def physicalGroup {L d : ℕ} (w : Coord 2 L→ℝ) (i : Fin (actualStack w d).length) :=
  listGroup (globalWire L (d+1)) w (actualStack w d) i.val

theorem canonical_owner_of_survivor {L d : ℕ} {w : Coord 2 L→ℝ} (endp : DistinctEnds w)
    (hd : d<L) (x : ℝ) (i : Fin (actualStack w d).length)
    (origin : ((actualStack w d).get i).origin =
      primitiveID (canonicalOwner w d x) (actualGateMask w (inputTwo x) d)) :
    (ownerCell w d x).isSome ∧ canonicalOwner w (d+1) x=physicalGroup w i := by
  have e : ownerCell w d x=some (physicalGroup w i) := by
    unfold ownerCell
    rw [←origin]
    exact actual_cellTable_survivor w endp d hd i
  exact ⟨by simp [e],owner_of_cell e⟩

abbrev GroupIndex {L d : ℕ} (w : Coord 2 L→ℝ) :=
  {e : ℕ // ∃ i : Fin (actualStack w d).length,physicalGroup w i=e}

/-- All positive tagged maximal runs of the numerical stack, not a quotient
chosen according to sample positions (the clipped raw domain is supplied
per tag, not a freely chosen weak order). -/
structure StackRunData {L d : ℕ} (w : Coord 2 L→ℝ) (K : Set ℝ) where
  rawDomain : Fin (actualStack w d).length → Set ℝ
  run : ∀ e : @GroupIndex L d w, SpineRun w (d+1) e.val K
  incl : ∀ e i, physicalGroup w i=e.val → rawDomain i ⊆ (run e).piece.domain
  ordered : ∀ i j,i≠j → (run i).hi≤(run j).lo ∨ (run j).hi≤(run i).lo

def certifiedRaw {L d : ℕ} {w : Coord 2 L→ℝ} {K : Set ℝ} (D : @StackRunData L d w K)
    (x : ℝ) (i : Fin (actualStack w d).length) : Prop :=
  x∈D.rawDomain i ∧ ((actualStack w d).get i).origin =
    primitiveID (canonicalOwner w d x) (actualGateMask w (inputTwo x) d)

/-- True-program provenance induces a shared owner for all retained inputs
on a run, even if no input realizes some of the other numeric runs. -/
theorem stageRuns_of_positive_records {L d : ℕ} {w : Coord 2 L→ℝ}
    (hend : DistinctEnds w) (hd : d<L) {K : Set ℝ} (G : ℝ→Prop)
    (D : @StackRunData L d w K)
    (find : ∀ x, G x → ∃ i, certifiedRaw D x i) :
    Nonempty (StageRuns w (d+1) K G) ∧ ∀ x,G x → (ownerCell w d x).isSome := by
  let idx (e : Occupied (canonicalOwner w (d+1)) G) : @GroupIndex L d w :=
    ⟨e.val,by
      obtain ⟨x,hx,he⟩ := e.property
      obtain ⟨i,_,hi⟩ := find x hx
      exact ⟨i,((canonical_owner_of_survivor hend hd x i hi).2).symm.trans he⟩⟩
  refine ⟨⟨{ run := fun e => D.run (idx e), member := ?_, ordered := ?_ }⟩,?_⟩
  · intro x hx
    obtain ⟨i,hm,hi⟩ := find x hx
    exact D.incl _ i (canonical_owner_of_survivor hend hd x i hi).2.symm hm
  · intro i j neq
    exact D.ordered (idx i) (idx j) (fun q => neq (Subtype.ext (congrArg (fun t : @GroupIndex L d w => t.val) q)))
  · intro x hx
    obtain ⟨i,_,hi⟩ := find x hx
    exact (canonical_owner_of_survivor hend hd x i hi).1

#print axioms stageRuns_of_positive_records
end CWL.Geometry

/-! ProgramInputSize -/

/-! Chronological raw slot count in a layer. Repeated cut parameters may
produce stationary slots; these are included, not silently dropped. -/
namespace CWL.Geometry

theorem programInput_length (L d : ℕ) (E : EndpointMask L) (w : CWL.Coord 2 L→ℝ)
    (seeds : List (NextSeed (2*d+1))) :
    (programInput L d E w seeds).length ≤ 3*seeds.length := by
  induction seeds with
  | nil => simp [programInput]
  | cons x xs ih =>
    have h := incomingSeedTags_length (globalWire L d) (globalRows L d)
      (globalEnds E d) w x.asEdge
    change ((incomingSeedTags (globalWire L d) (globalRows L d) (globalEnds E d) w x.asEdge).map
      IncomingSeedTag.asTag ++ programInput L d E w xs).length ≤ _
    rw [List.length_append,List.length_map,List.length_cons]
    omega

theorem program_push_budget {L d : ℕ} (w : CWL.Coord 2 L→ℝ)
    (h : (layerSeeds w d).length ≤ (2*d+1)^2+1) :
    (programInput L d (endpointMask w) w (layerSeeds w d)).length ≤ 4*((2*d+1)^2+1) := by
  have a := programInput_length L d (endpointMask w) w (layerSeeds w d)
  omega

#print axioms program_push_budget
end CWL.Geometry

/-! JoinCount -/


/-! Quantitative turn count for the *same* surviving tagged run used by
the next prescribed layer. A second independent compact arc is not used
to bound the number of input slots. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

theorem positive_fin_ends_inj {z : ℝ→Vec 2} {K : Set ℝ} (hn : NoReturn z K)
    {I : Type} [LinearOrder I] (lo hi : I→ℝ) (hl : ∀ i,lo i∈K) (hh : ∀ i,hi i∈K)
    (dur : ∀ i,lo i≤hi i) (order : ∀ i j,i<j → hi i≤lo j)
    (moving : ∀ i,z (lo i)≠z (hi i)) : Function.Injective (fun i => z (hi i)) := by
  have ne (i j : I) (lt : i<j) : z (hi i) ≠ z (hi j) := by
    intro eq
    have q := hn (hh i) (hh j) (hl j) (order i j lt) (dur j) eq
    exact moving j (q.trans eq)
  intro i j e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (ne i j lt e).elim
  · exact eq
  · exact (ne j i gt e.symm).elim

/-- The lengths of the finite tagged seed lists, not just of some abstract
minimal polygonal representation, are quadratically bounded. -/
theorem physical_seed_count {σ : Type*} {m n : ℕ} {P : SiteMap σ m n} {W : Fin n→PWire σ}
    {u : σ→ℝ} (e : TaggedEdge m n) (rs : List (TaggedEdge m n))
    (ok : ∀ t∈e::rs,Ready P W u t)
    (join : ∀ i<rs.length,vertex P u ((e::rs).getD i e).b =
      vertex P u ((e::rs).getD (i+1) e).a)
    {z : ℝ→Vec 2} {K : Set ℝ} (hn : NoReturn z K)
    (lo hi : Fin (e::rs).length→ℝ)
    (hl : ∀ i,lo i∈K) (hh : ∀ i,hi i∈K) (dur : ∀ i,lo i≤hi i)
    (order : ∀ i j,i<j → hi i≤lo j) (moving : ∀ i,z (lo i)≠z (hi i))
    (matchHi : ∀ i, z (hi i)=vertex P u ((e::rs).getD i.val e).b) :
    (seedLayout W u (e::rs)).length ≤ n^2+1 := by
  apply seed_layout_card e rs ok join
  intro i hi' j hj' eq
  let a : Fin (e::rs).length := ⟨i,by simp;omega⟩
  let b : Fin (e::rs).length := ⟨j,by simp;omega⟩
  have inj := positive_fin_ends_inj hn lo hi hl hh dur order moving
  exact congrArg Fin.val (inj ((matchHi a).trans (eq.trans (matchHi b).symm)))

#print axioms physical_seed_count
end CWL.Geometry

/-! SourceSaturation -/

/-! Recover complete original-domain clips of a physical maximal piece
after constant records and earlier gaps were suppressed. This is the
reason the next layer can use its entire chronological seed partition
rather than only the moving records currently occupied by sampled inputs. -/
noncomputable section
namespace CWL.GeoPiece
open Set CW4

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {z : ℝ→E} {a b : ℝ}
variable (P : GeoPiece z a b)

theorem back_exists (x : ℝ) :
    ∃ y, IsGreatest (P.domain ∩ Iic (max a x)) y :=
  (P.compact.inter_right isClosed_Iic).exists_isGreatest ⟨a,P.first,le_max_left a x⟩

def back (x : ℝ) : ℝ := Classical.choose (P.back_exists x)
theorem back_spec (x : ℝ) : IsGreatest (P.domain ∩ Iic (max a x)) (P.back x) :=
  Classical.choose_spec (P.back_exists x)
theorem back_mem (x : ℝ) : P.back x ∈ P.domain := (P.back_spec x).1.1

theorem back_mono : Monotone P.back := by
  intro x y h
  exact (P.back_spec y).2 ⟨P.back_mem _,(P.back_spec x).1.2.trans (max_le_max_left a h)⟩

theorem back_self (x : ℝ) (hx : x∈P.domain) : P.back x=x := by
  exact le_antisymm (by simpa only [max_eq_right (P.ordered hx).1] using (P.back_spec x).1.2)
    ((P.back_spec x).2 ⟨hx,le_max_right a x⟩)

theorem back_before (x : ℝ) (hx : x≤a) : P.back x=a := by
  exact le_antisymm (by simpa only [max_eq_left hx] using (P.back_spec x).1.2)
    (P.ordered (P.back_mem x)).1

theorem back_after (x : ℝ) (hx : b≤x) : P.back x=b := by
  exact le_antisymm (P.ordered (P.back_mem x)).2
    ((P.back_spec x).2 ⟨P.last,hx.trans (le_max_right a x)⟩)

/-- Every hole of the filled scalar-coordinate witness has equal endpoint
states, even if its original closed domain is not an interval. NoReturn
forces any ambient retained input in that hole to have this same state. -/
theorem back_center {K : Set ℝ} (hn : NoReturn z K) (incl : P.domain⊆K)
    {x : ℝ} (hx : x∈K) (hl : a≤x) (hr : x≤b) : z x=z (P.back x) := by
  obtain ⟨q,hq⟩ := (P.compact.inter_right isClosed_Ici).exists_isLeast
    (show (P.domain ∩ Ici x).Nonempty from ⟨b,P.last,hr⟩)
  have hp : P.back x≤x := by simpa only [max_eq_right hl] using (P.back_spec x).1.2
  have htime := hp.trans hq.1.2
  apply hn (incl (P.back_mem x)) (incl hq.1.1) hx hp hq.1.2
  have eq : P.τ (P.back x)=P.τ q := by
    apply le_antisymm (P.mono (P.back_mem x) hq.1.1 htime)
    by_contra! lt
    let t := (P.τ (P.back x)+P.τ q)/2
    have hlt : P.τ (P.back x)<t ∧ t<P.τ q := by dsimp [t]; constructor <;> linarith
    obtain ⟨y,hy,hval⟩ := P.filled _ (P.back_mem x) _ hq.1.1 htime t ⟨hlt.1.le,hlt.2.le⟩
    rcases le_total y x with h|h
    · have e := P.mono hy.1 (P.back_mem x) ((P.back_spec x).2 ⟨hy.1,h.trans (le_max_right a x)⟩)
      exact (not_lt_of_ge (hval ▸ e)) hlt.1
    · have e := P.mono hq.1.1 hy.1 (hq.2 ⟨hy.1,h⟩)
      exact (not_lt_of_ge (hval ▸ e)) hlt.2
  rw [P.affine _ (P.back_mem x),P.affine _ hq.1.1,eq]

theorem back_state {K : Set ℝ} (hn : NoReturn z K) (incl : P.domain⊆K)
    {u v : ℝ} (hu : u∈K) (hv : v∈K) (ha : z u=z a) (hb : z b=z v)
    {x : ℝ} (hx : x ∈ K∩Icc u v) : z x=z (P.back x) := by
  by_cases h₁ : x≤a
  · rw [P.back_before x h₁]
    exact (hn hu (incl P.first) hx.1 hx.2.1 h₁ ha).trans ha
  by_cases h₂ : b≤x
  · rw [P.back_after x h₂]; exact hn (incl P.last) hv hx.1 h₂ hx.2.2 hb
  exact P.back_center hn incl hx.1 (le_of_not_ge h₁) (le_of_not_ge h₂)

def saturate {K : Set ℝ} (hK : IsCompact K) (hn : NoReturn z K) (incl : P.domain⊆K)
    {u v : ℝ} (hu : u∈K) (hv : v∈K) (ua : u≤a) (bv : b≤v) (ha : z u=z a) (hb : z b=z v) :
    GeoPiece z u v where
  domain := K∩Icc u v
  compact := hK.inter_right isClosed_Icc
  ordered := inter_subset_right
  first := ⟨hu,le_rfl,ua.trans ((P.ordered P.last).1.trans bv)⟩
  last := ⟨hv,ua.trans ((P.ordered P.last).1.trans bv),le_rfl⟩
  τ := fun x => P.τ (P.back x)
  base := P.base
  dir := P.dir
  mono := fun x hx y hy h => P.mono (P.back_mem x) (P.back_mem y) (P.back_mono h)
  filled := by
    intro x hx y hy hxy t ht
    obtain ⟨q,hq,eq⟩ := P.filled _ (P.back_mem x) _ (P.back_mem y) (P.back_mono hxy) t ht
    have hqback := P.back_self q hq.1
    by_cases h₁ : q≤x
    · refine ⟨x,⟨hx,le_rfl,hxy⟩,le_antisymm ht.1 ?_⟩
      calc
        t = P.τ (P.back q) := by simpa only [hqback] using eq.symm
        _ ≤ P.τ (P.back x) := P.mono (P.back_mem q) (P.back_mem x) (P.back_mono h₁)
    by_cases h₂ : y≤q
    · refine ⟨y,⟨hy,hxy,le_rfl⟩,le_antisymm ?_ ht.2⟩
      calc
        P.τ (P.back y) ≤ P.τ (P.back q) := P.mono (P.back_mem y) (P.back_mem q) (P.back_mono h₂)
        _ = t := by simpa only [hqback] using eq
    · have xq := le_of_not_ge h₁
      have qy := le_of_not_ge h₂
      exact ⟨q,⟨⟨incl hq.1,ua.trans (P.ordered hq.1).1,(P.ordered hq.1).2.trans bv⟩,xq,qy⟩,
        by simpa only [hqback] using eq⟩
  affine := fun x hx => (P.back_state hn incl hu hv ha hb hx).trans (P.affine _ (P.back_mem x))

#print axioms saturate
end CWL.GeoPiece

/-! CompletePartition -/


/-! From the positively moving cores to an exhaustive chronological
partition by the finite program's seed list. It includes plateaus in the
retained original domain and therefore supports the *next* full program
iteration even when some seeds carry no sampled inputs. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

abbrev SeedIx {L : ℕ} (w : Coord 2 L→ℝ) (d : ℕ) := Fin (layerSeeds w d).length

structure SeedCores {L d : ℕ} (w : Coord 2 L→ℝ) (K : Set ℝ) (G : ℝ→Prop) where
  core : ∀ i : SeedIx w d, SpineRun w d ((layerSeeds w d).get i).origin K
  tag_eq : ∀ i,(core i).tag=(layerSeeds w d).get i
  ordered : ∀ i j,i<j → (core i).hi≤(core j).lo
  serves : ∀ x,G x → ∃ i, (core i).tag.origin=canonicalOwner w d x ∧ x∈(core i).piece.domain

structure SeedPartition {L d : ℕ} (w : Coord 2 L→ℝ) (K : Set ℝ) (G : ℝ→Prop) where
  lo : SeedIx w d → ℝ
  hi : SeedIx w d → ℝ
  piece : ∀ i,GeoPiece (layerState (weights w) d) (lo i) (hi i)
  clip : ∀ i,(piece i).domain=K∩Icc (lo i) (hi i)
  start : ∀ i,i.val=0 → lo i=0
  stop : ∀ i,i.val+1=(layerSeeds w d).length → hi i=1
  adj : ∀ i j,i.val+1=j.val → hi i=lo j
  firstValue : ∀ i,layerState (weights w) d (lo i) =
    (physicalCorner w d ((layerSeeds w d).get i).first).value w
  lastValue : ∀ i,layerState (weights w) d (hi i) =
    (physicalCorner w d ((layerSeeds w d).get i).last).value w
  moving : ∀ i, layerState (weights w) d (lo i) ≠ layerState (weights w) d (hi i)
  served : ∀ x,G x → ∃ i,((layerSeeds w d).get i).origin=canonicalOwner w d x ∧ x∈(piece i).domain

namespace SeedCores
variable {L d : ℕ} {w : Coord 2 L→ℝ} {K : Set ℝ} {G : ℝ→Prop} (C : @SeedCores L d w K G)

def prev (i : SeedIx w d) : SeedIx w d := ⟨i.val-1,(Nat.sub_le ..).trans_lt i.isLt⟩
def fromTime (i : SeedIx w d) := if i.val=0 then 0 else (C.core (prev i)).hi
def untilTime (i : SeedIx w d) := if i.val+1=(layerSeeds w d).length then 1 else (C.core i).hi

theorem prev_before {i : SeedIx w d} (hi : i.val≠0) : prev i < i := by
  change i.val - 1 < i.val;omega

theorem adjacent_times (i j : SeedIx w d) (e : i.val+1=j.val) : C.untilTime i = C.fromTime j := by
  have ne : i.val+1 ≠ (layerSeeds w d).length := by have := j.isLt;omega
  have jn : j.val≠0 := by omega
  have p : prev j=i := by apply Fin.ext; change j.val-1=i.val;omega
  change (if i.val+1=(layerSeeds w d).length then 1 else (C.core i).hi) = (if j.val=0 then 0 else (C.core (prev j)).hi)
  rw [if_neg ne,if_neg jn,p]

theorem from_le (D : K⊆seg) (i : SeedIx w d) : C.fromTime i ≤ (C.core i).lo := by
  unfold fromTime
  split
  · exact (D ((C.core i).included (C.core i).piece.first)).1
  · next he => exact C.ordered _ _ (prev_before he)

theorem le_until (D : K⊆seg) (i : SeedIx w d) : (C.core i).hi ≤ C.untilTime i := by
  unfold untilTime
  split
  · exact (D ((C.core i).included (C.core i).piece.last)).2
  · exact le_rfl

/-- The sole link hypothesis refers to equality of *already generated*
adjacent endpoint positions (which follows from SeedValidity/Connects);
it does not assert a physical order or a missing domain partition. -/
def toPartition (hK : IsCompact K) (simple : NoReturn (layerState (weights w) d) K)
    (sub : K⊆seg) (h₀ : (0:ℝ)∈K) (h₁ : (1:ℝ)∈K)
    (join : ∀ i j : SeedIx w d,i.val+1=j.val →
      (physicalCorner w d ((layerSeeds w d).get i).last).value w =
      (physicalCorner w d ((layerSeeds w d).get j).first).value w)
    (start : ∀ i : SeedIx w d,i.val=0 → layerState (weights w) d 0 =
      (physicalCorner w d ((layerSeeds w d).get i).first).value w)
    (stop : ∀ i : SeedIx w d,i.val+1=(layerSeeds w d).length → layerState (weights w) d 1 =
      (physicalCorner w d ((layerSeeds w d).get i).last).value w) :
    @SeedPartition L d w K G := by
  let z := layerState (weights w) d
  have left (i : SeedIx w d) : z (C.core i).lo =
      (physicalCorner w d ((layerSeeds w d).get i).first).value w := by
    exact (C.core i).firstValue.trans (congrArg (fun t : NextSeed (2*d+1) => (physicalCorner w d t.first).value w) (C.tag_eq i))
  have right (i : SeedIx w d) : z (C.core i).hi =
      (physicalCorner w d ((layerSeeds w d).get i).last).value w := by
    exact (C.core i).lastValue.trans (congrArg (fun t : NextSeed (2*d+1) => (physicalCorner w d t.last).value w) (C.tag_eq i))
  have ulo (i : SeedIx w d) : C.fromTime i ∈ K := by
    unfold fromTime; split
    · exact h₀
    · exact (C.core _).included (C.core _).piece.last
  have uhi (i : SeedIx w d) : C.untilTime i ∈ K := by
    unfold untilTime;split
    · exact h₁
    · exact (C.core i).included (C.core i).piece.last
  have eqL (i : SeedIx w d) : z (C.fromTime i)=z (C.core i).lo := by
    unfold fromTime;split
    · next e => exact (start i e).trans (left i).symm
    · next e =>
      have t : (prev i).val+1=i.val := by change i.val-1+1=i.val; omega
      exact (right (prev i)).trans ((join _ _ t).trans (left i).symm)
  have eqR (i : SeedIx w d) : z (C.untilTime i)=z (C.core i).hi := by
    unfold untilTime;split
    · next e => exact (stop i e).trans (right i).symm
    · rfl
  let R (i : SeedIx w d) := (C.core i).piece.saturate hK simple (C.core i).included
    (ulo i) (uhi i) (C.from_le sub i) (C.le_until sub i) (eqL i) (eqR i).symm
  refine {
    lo := C.fromTime,hi := C.untilTime,piece := R,clip := fun _ => rfl
    start := fun i e => by simp [fromTime,e]
    stop := fun i e => by simp [untilTime,e]
    adj := C.adjacent_times
    firstValue := fun i => (eqL i).trans (left i)
    lastValue := fun i => (eqR i).trans (right i)
    moving := fun i e => (C.core i).positive ((eqL i).symm.trans (e.trans (eqR i)))
    served := ?_ }
  intro x hx
  obtain ⟨i,hi,hmem⟩ := C.serves x hx
  exact ⟨i,(congrArg NextSeed.origin (C.tag_eq i)).symm.trans hi,(C.core i).included hmem,
    (C.from_le sub i).trans ((C.core i).piece.ordered hmem).1,
    ((C.core i).piece.ordered hmem).2.trans (C.le_until sub i)⟩

end SeedCores
#print axioms SeedCores.toPartition
end CWL.Geometry

/-! SeedPartitionLinks -/


noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

theorem connects_index {A B : Type} {fa fb : A→B} {start finish : B} {xs : List A}
    (H : Connects fa fb start finish xs) :
    (∀ i : Fin xs.length,i.val=0 → fa (xs.get i)=start) ∧
    (∀ i : Fin xs.length,i.val+1=xs.length → fb (xs.get i)=finish) ∧
    (∀ i j : Fin xs.length,i.val+1=j.val → fb (xs.get i)=fa (xs.get j)) := by
  induction xs generalizing start with
  | nil => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | cons a xs ih =>
    obtain ⟨h₀,hTail⟩ := H
    obtain ⟨hfirst,hlast,hpair⟩ := ih hTail
    constructor
    · intro i e
      have eq : i = (0 : Fin (xs.length+1)) := Fin.ext e
      subst i; exact h₀.symm
    constructor
    · intro i e
      rcases i with ⟨i,hi⟩; cases i with
      | zero =>
        cases xs with
        | nil => exact hTail
        | cons x ys => simp at e
      | succ k =>
        have kk : k<xs.length := by simpa using hi
        exact hlast ⟨k,kk⟩ (by simpa using e)
    · intro i j e
      rcases i with ⟨i,hi⟩;rcases j with ⟨j,hj⟩
      cases i with
      | zero =>
        have ej : j=1 := e.symm
        subst j
        have kk : 0<xs.length := by simpa using hj
        exact (hfirst ⟨0,kk⟩ rfl).symm
      | succ k =>
        have ej : j=k+2 := e.symm
        subst j
        have kk : k<xs.length := by simpa using hi
        have kk' : k+1<xs.length := by simp only [List.length_cons] at hj;omega
        exact hpair ⟨k,kk⟩ ⟨k+1,kk'⟩ rfl

theorem full_partition {L d : ℕ} {w : Coord 2 L→ℝ} {K : Set ℝ} {G : ℝ→Prop}
    (C : @SeedCores L d w K G) (hK : IsCompact K) (simple : NoReturn (layerState (weights w) d) K)
    (sub : K⊆seg) (h₀ : (0:ℝ)∈K) (h₁ : (1:ℝ)∈K) (hend : DistinctEnds w) (hd : d≤L) :
    Nonempty (@SeedPartition L d w K G) := by
  obtain ⟨start,stop,adj⟩ := connects_index (actual_program_invariants w hend d hd).2
  refine ⟨C.toPartition hK simple sub h₀ h₁ (fun i j e => ?_) (fun i e => ?_) (fun i e => ?_)⟩
  · rw [adj i j e]
  · rw [start i e]
    simpa [layerState,physicalCorner,cornerValue] using (history_endpoint_value w d hd 0).symm
  · rw [stop i e]
    simpa [layerState,physicalCorner,cornerValue] using (history_endpoint_value w d hd 1).symm

#print axioms full_partition
end CWL.Geometry

/-! PartitionInputs -/


/-! Form the complete actual list of next-layer input pieces by traversing
the entire prescribed old seed partition. The predicate carried by the
Forall₂ correspondence is arbitrary, so exact source and mask provenance
are preserved along with the numerical endpoint equalities. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

private theorem append_forallTwo {A B : Type*} {R : A→B→Prop}
    {xs ys : List A} {us vs : List B} (h : List.Forall₂ R xs us) (q : List.Forall₂ R ys vs) :
    List.Forall₂ R (xs++ys) (us++vs) := by
  induction h with
  | nil => exact q
  | cons _ _ ih => exact .cons ‹_› ih

def partitionBoundary {A : Type} (l : List A) (t : Fin l.length→ℝ) (k : ℕ) :=
  if h : k=0 then 0 else if q : k-1<l.length then t ⟨k-1,q⟩ else 1

theorem partition_boundary_succ {A : Type} (l : List A) (hi : Fin l.length→ℝ)
    {k : ℕ} (hk : k<l.length) : partitionBoundary l hi (k+1)=hi ⟨k,hk⟩ := by
  simp [partitionBoundary,hk]

theorem partition_boundary_start {L d : ℕ} {w : Coord 2 L→ℝ} {K : Set ℝ} {G : ℝ→Prop}
    (P : @SeedPartition L d w K G) (i : SeedIx w d) :
    partitionBoundary (layerSeeds w d) P.hi i.val=P.lo i := by
  cases eq : i.val with
  | zero => simp [partitionBoundary,←P.start i eq]
  | succ k =>
    have hk : k<(layerSeeds w d).length := by have := i.isLt;omega
    exact (partition_boundary_succ _ _ hk).trans (P.adj ⟨k,hk⟩ i eq.symm)

theorem source_partition_concat {L d : ℕ} {w : Coord 2 L→ℝ} {K : Set ℝ} {G : ℝ→Prop}
    (P : @SeedPartition L d w K G) (h₀ : (0:ℝ)∈K) (hsub : K⊆seg)
    (hne : (layerSeeds w d).length≠0) {z : ℝ→V 2} {H : Set ℝ} {B : Type}
    (tags : NextSeed (2*d+1) → List B) (R : PrescribedInput z H→B→Prop)
    (one : ∀ i : SeedIx w d,∃ xs, ExactInputs z H (P.lo i) (P.hi i) (P.piece i).domain xs ∧
      List.Forall₂ R xs (tags ((layerSeeds w d).get i))) :
    ∃ xs, ExactInputs z H 0 1 K xs ∧ List.Forall₂ R xs ((layerSeeds w d).flatMap tags) := by
  let seeds := layerSeeds w d
  let bd := partitionBoundary seeds P.hi
  have accumulate (k : ℕ) (hk : k≤seeds.length) :
      ∃ xs, ExactInputs z H 0 (bd k) (K∩Icc 0 (bd k)) xs ∧
        List.Forall₂ R xs ((seeds.take k).flatMap tags) := by
    induction k with
    | zero =>
      have hK : K∩Icc 0 (0:ℝ)={0} := by
        ext x;constructor
        · intro hx;exact mem_singleton_iff.mpr (le_antisymm hx.2.2 hx.2.1)
        · intro hx;rw [mem_singleton_iff.mp hx];exact ⟨h₀,le_rfl,le_rfl⟩
      change ∃ xs, ExactInputs z H 0 0 (K∩Icc 0 (0:ℝ)) xs ∧ _
      rw [hK]; exact ⟨[],.nil _,.nil⟩
    | succ k ih =>
      have hi : k<seeds.length := by omega
      let i : SeedIx w d := ⟨k,hi⟩
      obtain ⟨xs,hx,hr⟩ := ih hi.le
      obtain ⟨ys,hy,hq⟩ := one i
      have lo : bd k=P.lo i := partition_boundary_start P i
      have hh : bd (k+1)=P.hi i := partition_boundary_succ _ _ hi
      have hy' := Eq.mp (congrArg (fun q : ℝ => ExactInputs z H q (P.hi i) (P.piece i).domain ys) lo.symm) hy
      have hE := hx.append hy'
      have hu : (K∩Icc 0 (bd k))∪(P.piece i).domain=K∩Icc 0 (P.hi i) := by
        rw [P.clip,lo]
        have hP := (P.piece i).ordered (P.piece i).first
        ext x;constructor
        · rintro (hx|hx)
          · exact ⟨hx.1,hx.2.1,hx.2.2.trans hP.2⟩
          · exact ⟨hx.1,(hsub hx.1).1,hx.2.2⟩
        · rintro ⟨hx,a,b⟩
          exact (le_total x (P.lo i)).elim (fun he => Or.inl ⟨hx,a,he⟩) (fun he => Or.inr ⟨hx,he,b⟩)
      rw [hu] at hE
      rw [hh,List.take_succ_eq_append_getElem hi,List.flatMap_append]
      exact ⟨xs++ys,hE,by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using append_forallTwo hr hq⟩
  obtain ⟨xs,hX,hR⟩ := accumulate seeds.length le_rfl
  let i : SeedIx w d := ⟨seeds.length-1,by dsimp [seeds];omega⟩
  have last : i.val+1=seeds.length := by dsimp [i,seeds];omega
  have e : bd seeds.length=1 :=
    calc bd seeds.length = bd (i.val+1) := congrArg bd last.symm
         _ = P.hi i := partition_boundary_succ _ _ i.isLt
         _ = 1 := P.stop _ last
  rw [e,show K∩Icc 0 (1:ℝ)=K from inter_eq_left.mpr hsub] at hX
  exact ⟨xs,hX,by simpa only [List.take_length] using hR⟩

#print axioms source_partition_concat
end CWL.Geometry

/-! PhysicalAttach -/


/-! A prescribed (not existentially re-selected) tagged erasure execution
can be attached to the precise retained physical trace used for packing. -/
noncomputable section
namespace CWL
open CW4 Set Geometry

theorem physical_attach {L j n : ℕ} {w : Coord 2 L → ℝ} (hj : j+1≤L)
    (hend : DistinctEnds w) (old : PhysicalTrace w j)
    (S : TraceStack (layerState (weights w) (j+1))
      (spanUnion (erasedInputs old.family.lost j)) 0 1)
    (orig : S.original=old.family.retained j)
    (budget : S.spans.length ≤ 4*((2*j+1)^2+1))
    (chain : GeoChain (layerState (weights w) (j+1)) 0 1 S.domain n) :
    ∃ T : PhysicalTrace w (j+1),
      T.family.retained (j+1)=S.domain ∧
      (∀ d≤j,T.family.retained d=old.family.retained d) ∧
      ∀ x,traceGood T.family x → traceGood old.family x ∧
        x ∉ badSpans S.spans ∧ layerState (weights w) (j+1) x ∉ geometricExceptions w j := by
  have ev := geometricExceptions_card w j
  have count := stage_quadratic_budget j (2*j+1) (2*j+3) ((2*j+1)^2+1)
    S.spans.length (geometricExceptions w j).card le_rfl le_rfl le_rfl budget (ev.trans (by omega))
  obtain ⟨F,top,past,_,good⟩ := extend_with_stack_linked old.family S orig (geometricExceptions w j) count
  obtain ⟨k,hk,co⟩ := physical_coalescence (actualCarriers w (j+1)) chain S.simple
    (actual_state_distinct_ends hend hj) (fun x _ => actualCarriers_cover w _ x)
  let T : PhysicalTrace w (j+1) := {
    family := F
    chains := by
      intro d hd
      by_cases eq : d=j+1
      · subst d; rw [top]; exact ⟨k,by simpa [actualCarriers_length] using hk,co⟩
      · have h : d≤j := by omega
        rw [past d h]; exact old.chains d h
    simple := by
      intro d hd
      by_cases eq : d=j+1
      · subst d; rw [top]; exact S.simple
      · have h : d≤j := by omega
        rw [past d h]; exact old.simple d h
    avoids := by
      intro d hd x hx
      by_cases eq : d=j
      · subst d; exact (good x hx).2.2
      · exact old.avoids d (by omega) x (good x hx).1 }
  exact ⟨T,top,past,good⟩

#print axioms physical_attach
end CWL

/-! SeedInterior -/


/-! The original source edge of any kept sample in a supplied seed clip
is its canonical program edge, not an arbitrary edge chosen by the
Forall₂ construction. The only overlap of ordered closed clips is at an
already charged catalogue vertex. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set MvPolynomial

theorem SeedPartition.before {L d : ℕ} {w : Coord 2 L→ℝ} {K : Set ℝ} {G : ℝ→Prop}
    (P : @SeedPartition L d w K G) (i k : SeedIx w d) (lt : i<k) : P.hi i ≤ P.lo k := by
  have H (n : ℕ) (hn : n<(layerSeeds w d).length) (lt : i.val<n) : P.hi i≤P.lo ⟨n,hn⟩ := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : i.val=n
      · exact (P.adj i _ (by change i.val+1=n+1;omega)).le
      · have hn' : n<(layerSeeds w d).length := by omega
        let a : SeedIx w d := ⟨n,hn'⟩
        calc
          P.hi i ≤ P.lo a := ih hn' (by omega)
          _ ≤ P.hi a := ((P.piece a).ordered (P.piece a).first).2
          _ = P.lo ⟨n+1,hn⟩ := P.adj a _ rfl
  exact H k.val k.isLt lt

theorem SeedPartition.owner_on_surviving_clip {L j : ℕ} {w : Coord 2 L→ℝ}
    (T : PhysicalTrace w j) (P : @SeedPartition L j w (T.family.retained j) (traceGood T.family))
    (hj : j≤L) (endp : DistinctEnds w)
    (i : SeedIx w j) {x : ℝ} (hx : traceGood T.family x) (hm : x∈(P.piece i).domain) :
    ((layerSeeds w j).get i).origin=canonicalOwner w j x := by
  obtain ⟨k,hk,hmem⟩ := P.served x hx
  suffices e : i=k by simpa only [e] using hk
  cases j with
  | zero =>
    apply Fin.ext
    have a : i.val<1 := i.isLt
    have b : k.val<1 := k.isLt
    omega
  | succ d =>
    have avoid := T.avoids d (by omega) x hx
    let tag := (layerSeeds w (d+1)).get i
    have ok := (actual_program_invariants w endp (d+1) hj).1 tag (List.get_mem (layerSeeds w (d+1)) i)
    have leftD := (ok tag.first (by simp [tag])).1
    have rightD := (ok tag.last (by simp [tag])).1
    have ne₁ : x≠P.lo i := by
      intro e;apply avoid;rw [e,P.firstValue]
      apply physicalCorner_exception w hj
      simpa only [tag,physicalCorner,seedAt_asSeed] using leftD
    have ne₂ : x≠P.hi i := by
      intro e;apply avoid;rw [e,P.lastValue]
      apply physicalCorner_exception w hj
      simpa only [tag,physicalCorner,seedAt_asSeed] using rightD
    rcases lt_trichotomy i k with h|h|h
    · exact False.elim (ne₂ (le_antisymm ((P.piece i).ordered hm).2
        ((P.before i k h).trans ((P.piece k).ordered hmem).1)))
    · exact h
    · exact False.elim (ne₁ (le_antisymm (((P.piece k).ordered hmem).2.trans (P.before k i h))
        ((P.piece i).ordered hm).1))

#print axioms SeedPartition.owner_on_surviving_clip
end CWL.Geometry

/-! TraceOfTagged -/


/-! Keep the terminal tagged execution's precise original domain as
the latest physical trace; coalescence is used here only for its
numerical length witness, never as a new choice of the retained set. -/
noncomputable section
namespace CWL
open Set CW4

def traceOfTagged {L j : ℕ} {w : Coord 2 L→ℝ} (hj : j+1≤L) (sep : DistinctEnds w)
    (O : PhysicalTrace w j) (T : TraceFamily (weights w) (j+1) 100)
    {orig : ℕ→Set ℝ} {rs : List Geometry.Piece}
    (tags : TaggedTrace (layerState (weights w) (j+1)) orig 0 1 (T.retained (j+1)) rs)
    (simple : NoReturn (layerState (weights w) (j+1)) (T.retained (j+1)))
    (past : ∀ d≤j,T.retained d=O.family.retained d)
    (good : ∀x,traceGood T x → traceGood O.family x ∧ layerState (weights w) (j+1) x ∉ geometricExceptions w j) :
    PhysicalTrace w (j+1) where
  family := T
  chains := by
    intro d hd
    by_cases eq : d=j+1
    · subst d
      obtain ⟨n,hn,C⟩ := physical_coalescence (actualCarriers w (j+1)) tags.chain simple
        (actual_state_distinct_ends sep hj) (fun x _ => actualCarriers_cover w _ x)
      exact ⟨n,by simpa [actualCarriers_length] using hn,C⟩
    · have h : d≤j := by omega
      rw [past _ h]; exact O.chains d h
  simple := by
    intro d hd
    by_cases eq : d=j+1
    · subst d;exact simple
    · have h : d≤j := by omega
      rw [past _ h];exact O.simple d h
  avoids := by
    intro d hd x hx
    by_cases eq : d=j
    · subst d;exact (good x hx).2
    · exact O.avoids d (by omega) x (good x hx).1

#print axioms traceOfTagged
end CWL
