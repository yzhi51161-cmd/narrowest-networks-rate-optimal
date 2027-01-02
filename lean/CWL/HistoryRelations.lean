import CWL.HistoryBook

/-! Semantic transfer of local predicates on the history catalogue.
Nonzero denominators are always required before interpreting a homogeneous
point as an actual candidate. -/
noncomputable section
namespace CWL.Geometry
open MvPolynomial
variable {σ : Type*}

def Agree (a b : ℝ) : Prop := (0≤a ↔ 0≤b) ∧ (a≤0 ↔ b≤0)

theorem Agree.eq_zero {a b : ℝ} (h : Agree a b) : a=0 ↔ b=0 := by
  constructor
  · intro ha
    exact le_antisymm (h.2.mp (le_of_eq ha)) (h.1.mp (le_of_eq ha.symm))
  · intro hb
    exact le_antisymm (h.2.mpr (le_of_eq hb)) (h.1.mpr (le_of_eq hb.symm))

theorem Agree.lt_zero {a b : ℝ} (h : Agree a b) : a < 0 ↔ b < 0 := by
  simp only [← not_le]
  exact not_congr h.1

theorem gateSign_eval (w : σ→ℝ) (p : HomPoint σ) (r : PRow σ) (hp : eval w p.den ≠ 0) :
    eval w (gateSignTest p r) =
      r.apply w (p.value w) * (eval w p.den)^2 := by
  simp [gateSignTest,homGateNum,dotP,PRow.apply,HomPoint.value]
  field_simp [hp] <;> ring

theorem gateSign_correct (w : σ→ℝ) (p : HomPoint σ) (r : PRow σ) (hp : eval w p.den ≠ 0) :
    Agree (eval w (gateSignTest p r)) (r.apply w (p.value w)) := by
  rw [gateSign_eval w p r hp]
  have hd : 0 < (eval w p.den)^2 := sq_pos_of_ne_zero hp
  exact ⟨by simp [mul_nonneg_iff, hd.le, not_le.mpr hd], by simp [mul_nonpos_iff, hd.le, not_le.mpr hd]⟩

section Stage
variable {m n : ℕ} {old : Fin m → PWire σ} {new : Fin n → PWire σ}
variable {rows : Fin 2 → PRow σ} {ends : Fin 2 → HomPoint σ}
variable {u v : σ→ℝ}
variable (h : ∀ k : StageQuery m n,
    Agree (eval u (stagePoly old new rows ends k)) (eval v (stagePoly old new rows ends k)))

include h in
theorem stage_valid (p : HistPointID m n) :
    eval u (historyPoint old new rows ends p).den ≠ 0 ↔
      eval v (historyPoint old new rows ends p).den ≠ 0 :=
  not_congr (h (Sum.inl p)).eq_zero

include h in
theorem stage_order (p q : HistPointID m n) (j : Fin 2)
    (hp : eval u (historyPoint old new rows ends p).den ≠ 0)
    (hq : eval u (historyPoint old new rows ends q).den ≠ 0) :
    let a := historyPoint old new rows ends p
    let b := historyPoint old new rows ends q
    (a.value u j < b.value u j ↔ a.value v j < b.value v j) ∧
    (a.value u j = b.value u j ↔ a.value v j = b.value v j) := by
  let a := historyPoint old new rows ends p
  let b := historyPoint old new rows ends q
  have hu := orderTest_correct u a b j hp hq
  have hv := orderTest_correct v a b j ((stage_valid h p).mp hp) ((stage_valid h q).mp hq)
  have ht := h (Sum.inr (Sum.inl (p,q,j)))
  exact ⟨hu.1.symm.trans (ht.lt_zero.trans hv.1),hu.2.symm.trans (ht.eq_zero.trans hv.2)⟩

include h in
theorem stage_gate_sign (p : HistPointID m n) (j : Fin 2)
    (hp : eval u (historyPoint old new rows ends p).den ≠ 0) :
    Agree ((rows j).apply u ((historyPoint old new rows ends p).value u))
      ((rows j).apply v ((historyPoint old new rows ends p).value v)) := by
  have hu := gateSign_correct u (historyPoint old new rows ends p) (rows j) hp
  have hv := gateSign_correct v (historyPoint old new rows ends p) (rows j) ((stage_valid h p).mp hp)
  have ht := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p,j)))))
  exact ⟨hu.1.symm.trans (ht.1.trans hv.1),hu.2.symm.trans (ht.2.trans hv.2)⟩

include h in
theorem stage_incidence_zero (p : HistPointID m n) (w : WireID m n) :
    eval u (catalogueIncidence (historyPoint old new rows ends p) (historyWire old new w)) = 0 ↔
    eval v (catalogueIncidence (historyPoint old new rows ends p) (historyWire old new w)) = 0 :=
  (h (Sum.inr (Sum.inr (Sum.inl (p,w))))).eq_zero

include h in
theorem stage_direction_sign (w : WireID m n) (j : Fin 2) :
    Agree (eval u ((historyWire old new w).dir j)) (eval v ((historyWire old new w).dir j)) :=
  h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w,j))))))

include h in
theorem stage_parallel (w v' : WireID m n) :
    eval u (pDen (historyWire old new w) (historyWire old new v')) = 0 ↔
    eval v (pDen (historyWire old new w) (historyWire old new v')) = 0 :=
  (h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w,v')))))))).eq_zero

include h in
theorem stage_gate_slope_sign (w : WireID m n) (j : Fin 2) :
    Agree (eval u (cutDen (rows j) (historyWire old new w)))
      (eval v (cutDen (rows j) (historyWire old new w))) :=
  h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w,j))))))))

include h in
theorem stage_gate_base_sign (w : WireID m n) (j : Fin 2) :
    Agree (eval u (cutBase (rows j) (historyWire old new w)))
      (eval v (cutBase (rows j) (historyWire old new w))) :=
  h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (w,j))))))))

end Stage

#print axioms stage_order
#print axioms stage_gate_sign
#print axioms stage_parallel
end CWL.Geometry
