import CW2.FastPassReadyOuter
import CW2.FastScanPlan

noncomputable section
namespace CW2.Fast

theorem prepare_scan_outer {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (ps : List ScanSpec) (n : ℕ) (P γ tol : ℝ) (code : ℕ→ℝ)
    (hg : 0 < γ) (hg' : γ < 1) (htol : 0 < tol)
    (hvalid : ∀ t∈ps, t.Valid n P code) :
    ∃ plan : List PlannedPass, plan.map PlannedPass.spec=ps ∧
      ∃ radius : ℝ, 0 < radius ∧
      (∀ t∈plan, 0 < t.θ) ∧
      (∀ t∈plan, ∀ q p ε : ℝ,
        (p ≤ γ/2 ∨ P-γ/2 ≤ p) → t.map α γ ε (q,p)=(q,p)) ∧
      (∀ t∈plan, ∀ i < n, ∀ q p ε : ℝ,
        |q-code i| ≤ radius/2 → -γ/2 ≤ p → p ≤ P+γ/2 →
        0 ≤ ε → ε*t.spec.B ≤ radius/2 →
        ∃ u : ℝ, t.map α γ ε (q,p)=(q+ε*u,p) ∧ |u| ≤ 2*t.spec.B ∧
          |u-t.spec.value γ i p| ≤ tol) := by
  induction ps with
  | nil => exact ⟨[],rfl,1,zero_lt_one,by simp,by simp,by simp⟩
  | cons t ps ih =>
    have ht := hvalid t (by simp)
    obtain ⟨hm,ha,ho,ho',hP,hr,hs,hpm⟩ := ht
    obtain ⟨r,θ,hr0,hθ,hguard,hrow⟩ := prepare_pass_outer hα hα1 n t.blocks hm t.scale t.offset
      t.amp γ tol hg (by linarith) ho ho' htol t.word t.marks code t.signs hr hs hpm
    obtain ⟨pl,hpl,r',hr'0,hθ',hg',hrow'⟩ := ih (fun x hx => hvalid x (by simp [hx]))
    let tp : PlannedPass := ⟨t,θ⟩
    let radius := min r r'
    have hrad : 0 < radius := lt_min hr0 hr'0
    have hrd : radius ≤ r := min_le_left _ _
    have hrd' : radius ≤ r' := min_le_right _ _
    refine ⟨tp::pl,by simp [tp,hpl],radius,hrad,?_,?_,?_⟩
    · intro a ha'
      rcases List.mem_cons.mp ha' with e | e
      · subst a; exact hθ
      · exact hθ' a e
    · intro a ha' q p ε hp
      rcases List.mem_cons.mp ha' with e | e
      · subst a
        exact hguard q p ε (by simpa [hP] using hp)
      · exact hg' a e q p ε hp
    · intro a ha' i hi q p ε hq hp hp' he hB
      rcases List.mem_cons.mp ha' with e | e
      · subst a
        change ε*(2*|t.amp| * (t.blocks:ℝ)) ≤ radius/2 at hB
        exact hrow i hi q p ε (by linarith) hp (by simpa [hP] using hp') he (by linarith)
      · exact hrow' a e i hi q p ε (by linarith) hp hp' he (by linarith)


end CW2.Fast
