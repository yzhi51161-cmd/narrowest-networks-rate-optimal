import CWL.ProjectedLines

/-! A full-block prefix of positive/nonpositive masks supplies the actual
time and axis of the last reset, even with rank loss or equality at a gate.
There are only 2r possible nonempty labels after r steps of a block. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4

def pass2 (m : Fin 2 → Bool) : Prop := m 0 = true ∧ m 1 = true
instance (m : Fin 2 → Bool) : Decidable (pass2 m) := inferInstanceAs (Decidable (_ ∧ _))
def freshAxis (m : Fin 2 → Bool) : Fin 2 := if m 0 then 0 else 1

def recentLabel (m : ℕ → Fin 2 → Bool) : (r : ℕ) → Option (Fin r × Fin 2)
  | 0 => none
  | r+1 => if pass2 (m r) then
      (recentLabel m r).map (fun v => (v.1.castSucc,v.2))
    else some (Fin.last r,freshAxis (m r))

theorem recentLabel_congr (m m' : ℕ → Fin 2 → Bool) (r : ℕ) (h : ∀ s < r, m s = m' s) :
    recentLabel m r = recentLabel m' r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [recentLabel,h r (by omega),ih (fun s hs => h s (by omega))]

theorem recentLabel_none (m : ℕ → Fin 2 → Bool) (r : ℕ) :
    recentLabel m r = none ↔ ∀ s < r, pass2 (m s) := by
  induction r with
  | zero => simp [recentLabel]
  | succ r ih =>
    by_cases g : pass2 (m r)
    · simp only [recentLabel,if_pos g,Option.map_eq_none_iff,ih]
      exact ⟨fun a s hs => (lt_or_eq_of_le (Nat.le_of_lt_succ hs)).elim (a s) (fun e => e ▸ g),
        fun a s hs => a s (by omega)⟩
    · simp only [recentLabel,if_neg g,reduceCtorEq,false_iff]
      exact fun a => g (a r (by omega))

def carrierAt (L s : ℕ) : (r : ℕ) → Fin r → Fin 2 → PWire (Coord 2 L)
  | 0, t, _ => Fin.elim0 t
  | r+1, t, j => Fin.lastCases (polyAxis _ j) (fun i => projectedStep (s+r) (carrierAt L s r i j)) t

theorem carrierAt_degree (L s r : ℕ) (t : Fin r) (j : Fin 2) :
    (carrierAt L s r t j).degreeLE r := by
  induction r with
  | zero => exact Fin.elim0 t
  | succ r ih =>
    refine Fin.lastCases ?_ (fun i => ?_) t
    · fin_cases j <;> simp [carrierAt,polyAxis,PWire.degreeLE,P2.degreeLE]
    · simpa only [carrierAt,Fin.lastCases_castSucc] using projectedStep_degree (s+r) (ih i)

def strictMask (y : Vec 2) (j : Fin 2) : Bool := decide (0 < y j)

theorem pass2_keeps (y : Vec 2) (h : pass2 (strictMask y)) :
    coordAct 0 y = y := by
  apply relu_keeps_nonnegative
  intro j
  have h' : 0 < y 0 ∧ 0 < y 1 := by simpa [pass2,strictMask] using h
  fin_cases j
  · exact h'.1.le
  · exact h'.2.le

theorem freshAxis_contains (y : Vec 2) (h : ¬ pass2 (strictMask y)) :
    ∃ t : ℝ, (axis (freshAxis (strictMask y))).atParam t = coordAct 0 y := by
  by_cases e : 0 < y 0
  · have hn : y 1 ≤ 0 := by
      by_contra! h'
      exact h (by simp [pass2,strictMask,e,h'])
    refine ⟨coordAct 0 y 0,?_⟩
    funext j; fin_cases j <;> simp [freshAxis,strictMask,e,axis,coordAct,scalarAct,max_eq_right hn]
  · have hn : y 0 ≤ 0 := le_of_not_gt e
    refine ⟨coordAct 0 y 1,?_⟩
    funext j; fin_cases j <;> simp [freshAxis,strictMask,e,axis,coordAct,scalarAct,max_eq_right hn]

def realBlockMask {L} (w : Coord 2 L → ℝ) (y : Vec 2) (s r : ℕ) :=
  strictMask (affineStep (weights w (s+r)) (run 0 (weights w) y (s+r)))

theorem true_label_carrier {L} (w : Coord 2 L → ℝ) (y : Vec 2) (s r : ℕ)
    (t : Fin r) (j : Fin 2) (h : recentLabel (realBlockMask w y s) r = some (t,j)) :
    ∃ u : ℝ, ((carrierAt L s r t j).evaluate w).atParam u = run 0 (weights w) y (s+r) := by
  induction r generalizing j with
  | zero => exact Fin.elim0 t
  | succ r ih =>
    let z := affineStep (weights w (s+r)) (run 0 (weights w) y (s+r))
    change ∃ u, _ = coordAct 0 z
    by_cases e : pass2 (realBlockMask w y s r)
    · simp only [recentLabel,if_pos e] at h
      cases H : recentLabel (realBlockMask w y s) r with
      | none => simp [H] at h
      | some v =>
        obtain ⟨old,axisID⟩ := v
        simp only [H,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨u,hu⟩ := ih old axisID H
        refine ⟨u,?_⟩
        simp only [carrierAt,Fin.lastCases_castSucc,projectedStep_eval,hu]
        exact (pass2_keeps z e).symm
    · simp only [recentLabel,if_neg e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simpa only [carrierAt,Fin.lastCases_last,polyAxis_eval] using freshAxis_contains z e

end CWL.Geometry
