import CWL.CanonicalArcCore
import CWL.CarrierMerge
import CWL.CarrierSlice
import CWL.ExceptionGeometry
import CWL.ActualBad

/-! A survivor cannot lie at the isolated intersection of its last-reset
carrier and the carrier of its actual straight run. Hence projected rank
data may use the ENTIRE run on the former carrier, not merely its sample. -/
noncomputable section
namespace CWL
open CW4 Set Geometry

theorem GeoPiece.line_through_ends {z : ℝ → Vec 2} {a b : ℝ} (P : GeoPiece z a b)
    (hn : z a ≠ z b) (e : Wire 2) {u v : ℝ} (hu : z a = e.atParam u) (hv : z b = e.atParam v)
    (x : ℝ) (hx : x ∈ P.domain) : z x ∈ range e.atParam := by
  have hd : P.τ b-P.τ a≠0 := sub_ne_zero.mpr (P.nonconstant_coord hn).2.ne.symm
  refine ⟨u+(P.τ x-P.τ a)/(P.τ b-P.τ a)*(v-u),?_⟩
  funext j
  have ha := congrFun ((P.affine a P.first).symm.trans hu) j
  have hb := congrFun ((P.affine b P.last).symm.trans hv) j
  rw [P.affine x hx]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Wire.atParam_coord] at ha hb ⊢
  field_simp [hd]
  linear_combination (P.τ x-P.τ b)*ha + (P.τ a-P.τ x)*hb

theorem GeoPiece.catalogued_run {z : ℝ → Vec 2} {a b : ℝ} (P : GeoPiece z a b)
    (hn : z a ≠ z b) (ws : List (Wire 2)) (cov : ∀ x ∈ P.domain, Covers ws (z x)) :
    ∃ f ∈ ws, ∀ x ∈ P.domain, z x ∈ range f.atParam := by
  obtain ⟨f,hf,u,v,hu,hv⟩ := segmentCoverToCarrier_proved ws (z a) (z b) hn (fun t ht => by
    obtain ⟨x,hx,h⟩ := P.interpolated_state t ht
    exact h ▸ cov x hx)
  exact ⟨f,hf,P.line_through_ends hn f hu hv⟩

/-- This is precisely where exclusion of BOTH point-degenerate carriers
and transverse catalogue crossings is used. Coincident lines may keep
different identifiers, without changing the Cartesian pivot order. -/
theorem GeoPiece.regular_support {z : ℝ → Vec 2} {a b : ℝ} (P : GeoPiece z a b)
    (hn : z a ≠ z b) (ws : List (Wire 2)) (cov : ∀ x ∈ P.domain, Covers ws (z x))
    (e : Wire 2) {x : ℝ} (hx : x ∈ P.domain) (hx' : z x ∈ range e.atParam)
    (baseAvoid : z x ≠ e.base) (crossAvoid : ∀ f ∈ ws, z x ≠ crossPoint f e) :
    ∀ t ∈ P.domain, z t ∈ range e.atParam := by
  obtain ⟨f,hf,cover⟩ := P.catalogued_run hn ws cov
  obtain ⟨u,hu⟩ := cover x hx
  obtain ⟨v,hv⟩ := hx'
  have hdir : e.dir ≠ 0 := by
    intro h; apply baseAvoid; rw [←hv]; simp [Wire.atParam,h]
  have hpar : crossDen f e = 0 := by
    by_contra h; exact crossAvoid f hf (hu.symm.trans (Wire.crossing_eq (hu.trans hv.symm) h))
  exact fun t ht => parallel_range_subset hdir hpar (hu.trans hv.symm) (cover t ht)

theorem blockWire_mem {L} (w : Coord 2 L → ℝ) (s r : ℕ) (g : Fin r × Fin 2) :
    blockWire w s r g ∈ actualCarriers w (s+r) :=
  List.mem_map.mpr ⟨_,carrierAt_mem L s r g.1 g.2,rfl⟩

theorem GeoPiece.regular_label_run {L} {w : Coord 2 L → ℝ} (s r : ℕ) (g : Fin r × Fin 2)
    (hL : s+r ≤ L) {a b : ℝ} (P : GeoPiece (layerState (weights w) (s+r)) a b)
    (hne : layerState (weights w) (s+r) a ≠ layerState (weights w) (s+r) b)
    {x : ℝ} (hx : x ∈ P.domain)
    (avoid : ∀ j, s+r=j+1 → layerState (weights w) (j+1) x ∉ geometricExceptions w j)
    (hg : recentLabel (realBlockMask w (inputTwo x) s) r = some g) :
    ∀ t ∈ P.domain, layerState (weights w) (s+r) t ∈ range (blockWire w s r g).atParam := by
  let d := s+r-1
  have hr : 0<r := by have := g.1.isLt; omega
  have ed : s+r = d+1 := by dsimp [d]; omega
  have hgood := avoid d ed
  have he := blockWire_mem w s r g
  apply P.regular_support hne _ (fun t _ => actualCarriers_cover w (s+r) t) _ hx
    (true_label_carrier w (inputTwo x) s r g.1 g.2 hg)
  · intro h
    apply hgood
    rw [←ed,h]
    exact exception_newBase (w:=w) (j:=d) (ed ▸ he)
  · intro f hf h
    apply hgood
    rw [←ed,h]
    exact exception_newCrossing (w:=w) (j:=d) (ed ▸ hf) (ed ▸ he)

theorem GeoPiece.actual_label_run {L} {w : Coord 2 L → ℝ} (s r : ℕ) (g : Fin r × Fin 2)
    (hL : s+r ≤ L) {a b : ℝ} (P : GeoPiece (layerState (weights w) (s+r)) a b)
    (hne : layerState (weights w) (s+r) a ≠ layerState (weights w) (s+r) b)
    {x ε : ℝ} (hx : x ∈ P.domain) (good : actualGood L w ε x)
    (hg : recentLabel (realBlockMask w (inputTwo x) s) r = some g) :
    ∀ t ∈ P.domain, layerState (weights w) (s+r) t ∈ range (blockWire w s r g).atParam :=
  P.regular_label_run s r g hL hne hx
    (fun j e => actual_good_avoids good j (by omega)) hg

#print axioms GeoPiece.catalogued_run
#print axioms GeoPiece.actual_label_run
end CWL
