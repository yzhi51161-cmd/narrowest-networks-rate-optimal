import CWL.RecentCarriers

/-! The row tested after a reset is genuinely a one-dimensional affine
functional of a Cartesian coordinate on its common carrier. Singular
carriers are constant and do not require division by zero. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4

def rowDirection (R : Row 2) (e : Wire 2) (j : Fin 2) : ℝ :=
  R j (some 0)*e.dir 0+R j (some 1)*e.dir 1

theorem row_on_wire (R : Row 2) (e : Wire 2) (j : Fin 2) (t : ℝ) :
    affineStep R (e.atParam t) j = rowDirection R e j*t + affineStep R e.base j := by
  simp [affineStep,Wire.atParam_coord,rowDirection,Fin.sum_univ_two]
  ring

def pivot (e : Wire 2) : Fin 2 := if e.dir 0 = 0 then 1 else 0

theorem zero_pivot (e : Wire 2) (he : e.dir (pivot e) = 0) :
    e.dir 0 = 0 ∧ e.dir 1 = 0 := by
  by_cases h : e.dir 0 = 0
  · exact ⟨h,by simpa [pivot,h] using he⟩
  · exact False.elim (h (by simpa [pivot,h] using he))

def gateSlope (R : Row 2) (e : Wire 2) (j : Fin 2) :=
  rowDirection R e j / e.dir (pivot e)

def gateBias (R : Row 2) (e : Wire 2) (j : Fin 2) :=
  affineStep R e.base j - gateSlope R e j * e.base (pivot e)

theorem gate_cartesian (R : Row 2) (e : Wire 2) (j : Fin 2) (z : Vec 2)
    (h : ∃ t, e.atParam t = z) :
    affineStep R z j = gateSlope R e j * z (pivot e) + gateBias R e j := by
  obtain ⟨t,rfl⟩ := h
  rw [row_on_wire]
  simp only [gateSlope,gateBias,Wire.atParam_coord]
  by_cases he : e.dir (pivot e) = 0
  · obtain ⟨h0,h1⟩ := zero_pivot e he
    simp [rowDirection,h0,h1,he]
  · field_simp [he]; ring

def blockWire {L} (w : Coord 2 L → ℝ) (s r : ℕ) (v : Fin r × Fin 2) : Wire 2 :=
  (carrierAt L s r v.1 v.2).evaluate w

/-- Gate coefficients depend on the weight array, time and reset label,
not on the individual input. The original state remains unchanged. -/
theorem true_gate_formula {L} (w : Coord 2 L → ℝ) (y : Vec 2) (s r : ℕ)
    (v : Fin r × Fin 2)
    (hv : recentLabel (realBlockMask w y s) r = some v) (j : Fin 2) :
    let e := blockWire w s r v
    let z := run 0 (weights w) y (s+r)
    let R := weights w (s+r)
    affineStep R z j = gateSlope R e j * z (pivot e) + gateBias R e j := by
  apply gate_cartesian
  exact true_label_carrier w y s r v.1 v.2 hv

end CWL.Geometry
