import CWL.ActualLayerCodes

noncomputable section
namespace CWL.Geometry
open CWL

theorem pivot_separates (e : Wire 2) {z z' : Vec 2} (hz : ∃t,e.atParam t = z)
    (hz' : ∃t,e.atParam t = z') (h : z (pivot e) = z' (pivot e)) : z=z' := by
  obtain ⟨t,rfl⟩ := hz
  obtain ⟨u,rfl⟩ := hz'
  simp only [Wire.atParam_coord,add_left_inj] at h
  by_cases hd : e.dir (pivot e) = 0
  · obtain ⟨h0,h1⟩ := zero_pivot e hd
    funext j
    fin_cases j <;> simp [Wire.atParam_coord,h0,h1]
  · have eq : t=u := mul_right_cancel₀ hd h
    rw [eq]

theorem shared_label_injective {L : ℕ} (w : Coord 2 L → ℝ) (i j : Vec 2) (s r : ℕ)
    (v : Fin r × Fin 2) (hi : recentLabel (realBlockMask w i s) r = some v)
    (hj : recentLabel (realBlockMask w j s) r = some v)
    (hn : run 0 (weights w) i (s+r) ≠ run 0 (weights w) j (s+r)) :
    realizedPos w i s r v ≠ realizedPos w j s r v := by
  intro e
  apply hn
  exact pivot_separates (blockWire w s r v)
    (true_label_carrier w i s r v.1 v.2 hi)
    (true_label_carrier w j s r v.1 v.2 hj) e

/-- Distinct edge interiors on one support are disjoint coordinate intervals.
Sorting their left coordinates sorts every admissible pair of interior samples. -/
theorem sorted_interiors {a b c d x y : ℝ} (lo : a ≤ c)
    (no : Disjoint (Set.Ioo a b) (Set.Ioo c d))
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo c d) : x < y := by
  by_contra! h
  exact Set.disjoint_left.mp no ⟨lo.trans_lt hy.1, h.trans_lt hx.2⟩ hy

/-- Along a fixed oriented old edge it suffices to get a weak order from the
retained parametrization; point separation makes it strictly ordered. -/
theorem strict_edge_order {I : Type} (z : I → ℝ) (i j : I) (dir : Bool)
    (h : if dir then z i ≤ z j else z j ≤ z i) (hn : z i ≠ z j) :
    if dir then z i < z j else z j < z i := by
  cases dir <;> simp_all [lt_of_le_of_ne,Ne.symm]

end CWL.Geometry
