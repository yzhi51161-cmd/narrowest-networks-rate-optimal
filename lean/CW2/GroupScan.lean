import CW2.GroupMarker
import CW2.GroupRun

noncomputable section
namespace CW2.Grouped

theorem preparePlan {α : ℝ} (hα : 0 < α) (hα1 : α <1)
    (ps : List ScanSpec) (n : ℕ) (P γ tol : ℝ) (code : ℕ→ℝ)
    (hg : 0 < γ) (hg' : γ <1) (htol : 0 < tol)
    (hvalid : ∀t∈ps,t.Valid n P code) :
    ∃ pl : List Fast.PlannedPass, pl.map Fast.PlannedPass.spec=ps ∧
      ∃ radius : ℝ, 0 < radius ∧
      (∀t∈pl, ∀q p ε : ℝ, (p ≤ γ/2 ∨ P-γ/2 ≤ p) → rawPass t α γ ε (q,p)=(q,p)) ∧
      (∀t∈pl, ∀i < n, ∀q p ε:ℝ, |q-code i| ≤ radius/2 → -γ/2 ≤ p → p ≤ P+γ/2 →
        0 ≤ ε → ε*t.spec.B ≤ radius/2 → ∃u, rawPass t α γ ε (q,p)=(q+ε*u,p) ∧
          |u| ≤ t.spec.B ∧ |u-rawValue t.spec γ i p| ≤ tol) := by
  induction ps with
  | nil => exact ⟨[],rfl,1,zero_lt_one,by simp,by simp⟩
  | cons t ps ih =>
    obtain ⟨r,θ,hr,hθ,hext,hrw⟩ := prepare_signed_pass hα hα1 t n P γ tol code hg hg' htol
      (hvalid t List.mem_cons_self)
    obtain ⟨pl,hpl,r',hr',hext',hrw'⟩ := ih (fun s hs => hvalid s (List.mem_cons_of_mem _ hs))
    let tp : Fast.PlannedPass := ⟨t,θ⟩
    let rad := min r r'
    have hle : rad ≤ r := min_le_left _ _
    have hle' : rad ≤ r' := min_le_right _ _
    refine ⟨tp::pl,by simp [tp,hpl],rad,lt_min hr hr',?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with h|h
      · subst a; exact hext
      · exact hext' a h
    · intro a ha i hi q p ε hq hp hp' hε hB
      rcases List.mem_cons.mp ha with h|h
      · subst a; change ε*t.B ≤ rad/2 at hB
        exact hrw i hi q p ε (by linarith) hp hp' hε (by linarith)
      · exact hrw' a h i hi q p ε (by linarith) hp hp' hε (by linarith)

private theorem chain_ext (α γ ε q p : ℝ) (pl : List Fast.PlannedPass)
    (h : ∀t∈pl,∀q,rawPass t α γ ε (q,p)=(q,p)) :
    rawChain α γ ε pl (q,p)=(q,p) := by
  induction pl with
  | nil => rfl
  | cons t pl ih =>
    simp only [rawChain,Function.comp_apply,h t List.mem_cons_self]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem step_word (α γ ε tol : ℝ) (i : ℕ) (p : ℝ) (pl : List Fast.PlannedPass) (z : Point) :
    applySteps (pl.map fun t => (⟨rawPass t α γ ε,rawValue t.spec γ i p,t.spec.B,tol⟩:DepositStep)) z =
      rawChain α γ ε pl z := by
  induction pl generalizing z with
  | nil => rfl
  | cons t pl ih => exact ih _

theorem group_B_nonneg (ps : List ScanSpec) : 0 ≤ (ps.map ScanSpec.B).sum := by
  apply List.sum_nonneg
  intro b hb
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
  unfold ScanSpec.B; positivity

theorem group_B_le (ps : List ScanSpec) (t : ScanSpec) (ht : t∈ps) :
    t.B ≤ (ps.map ScanSpec.B).sum := by
  induction ps with
  | nil => simp at ht
  | cons s ps ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ht with e|h
    · subst t; linarith [group_B_nonneg ps]
    · have h0 : 0 ≤ s.B := by unfold ScanSpec.B; positivity
      linarith [ih h]

/-- Prepare each group's raw increments independently of the input compact
set, loader error, detour tubes, and scalar realization tolerance. -/
theorem prepareGroup {α : ℝ} (hα : 0 < α) (hα1 : α <1)
    (ps : List ScanSpec) (n maxM : ℕ) (P γ tol : ℝ) (code : ℕ→ℝ)
    (hg : 0 < γ) (hg' : γ <1) (htol : 0 < tol)
    (hvalid : ∀t∈ps,t.Valid n P code)
    (hpow : ∀t∈ps,t.blocks=2^t.blocks.log2)
    (hmax : ∀t∈ps,t.blocks ≤ maxM)
    (hn : ps.Pairwise (Fusion.PassNested γ)) :
    ∃ (G : GroupSpec) (r : ℝ), 0 < r ∧
      G.amp=(ps.map ScanSpec.B).sum ∧ G.cost=(ps.map groupPassCost).sum+4*(maxM-1) ∧
      (∀i p,G.expected i p=(ps.map (fun t => rawValue t γ i p)).sum) ∧
      (∀ε, ApproxCompiles α G.cost (G.raw ε)) ∧
      (∀q p ε, (p ≤ γ/2 ∨ P-γ/2 ≤ p) → G.raw ε (q,p)=(q,p)) ∧
      (∀i < n,∀q p ε, |q-code i| ≤ r/2 → -γ/2 ≤ p → p ≤ P+γ/2 → 0 ≤ ε → ε*G.amp ≤ r/2 →
        ∃u,G.raw ε (q,p)=(q+ε*u,p) ∧ |u| ≤ G.amp ∧ |u-G.expected i p| ≤ tol) := by
  let τ := tol/((ps.length:ℝ)+1)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨pl,hpl,rad,hrad,hext,hrw⟩ := preparePlan hα hα1 ps n P γ τ code hg hg' hτ hvalid
  let G : GroupSpec :=
    ⟨fun ε => rawChain α γ ε pl,(ps.map ScanSpec.B).sum,
      fun i p => (ps.map fun t => rawValue t γ i p).sum,(ps.map groupPassCost).sum+4*(maxM-1)⟩
  have mem (t : Fast.PlannedPass) (ht : t∈pl) : t.spec∈ps := hpl ▸ List.mem_map_of_mem ht
  refine ⟨G,rad/2,by positivity,rfl,rfl,fun i p => rfl,?_,?_,?_⟩
  · intro ε
    have hc := approx_chain hα hα1 pl γ ε maxM (fun t ht => hmax t.spec (mem t ht))
      (fun t ht => by
        obtain ⟨_,ha,ho,ho',_⟩ := hvalid t.spec (mem t ht)
        exact depositApprox hα hα1 t γ ε hg (by linarith) ho ho' (hpow t.spec (mem t ht)))
      (by have h := hn; rw [←hpl,List.pairwise_map] at h; exact h)
    simpa only [G,chainCost,←hpl,List.map_map,Function.comp_def] using hc
  · intro q p ε hp
    exact chain_ext α γ ε q p pl (fun t ht x => hext t ht x p ε hp)
  · intro i hi q p ε hq hp hp' hε heA
    let steps := pl.map (fun t => (⟨rawPass t α γ ε,rawValue t.spec γ i p,t.spec.B,τ⟩:DepositStep))
    have hA : sumAmplitude steps=G.amp := by
      dsimp only [G,steps,sumAmplitude]; rw [←hpl,List.map_map,List.map_map]; rfl
    have hV : sumTarget steps=G.expected i p := by
      dsimp only [G,steps,sumTarget]; rw [←hpl,List.map_map,List.map_map]; rfl
    have hE : sumError steps=(pl.length:ℝ)*τ := by simp [steps,sumError,List.map_map,Function.comp_def]
    have hbound (d : DepositStep) (hd : d∈steps) : 0 ≤ d.amplitude := by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
      change 0 ≤ t.spec.B
      unfold ScanSpec.B; positivity
    have hin : |q-code i|+ε*sumAmplitude steps ≤ rad/2 := by rw [hA]; linarith
    have hsteps (d : DepositStep) (hd : d∈steps) (x : ℝ) (hx : |x-code i| ≤ rad/2) :
        ∃u,d.f (x,p)=(x+ε*u,p) ∧ |u| ≤ d.amplitude ∧ |u-d.target| ≤ d.error := by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
      apply hrw t ht i hi x p ε hx hp hp' hε
      have hB : t.spec.B ≤ G.amp := group_B_le ps t.spec (mem t ht)
      linarith [mul_le_mul_of_nonneg_left hB hε]
    obtain ⟨u,h1,h2,h3⟩ := steps_exact_horizontal steps (code i) p q ε (rad/2) hε hbound hin hsteps
    rw [step_word α γ ε τ i p pl] at h1
    rw [hA] at h2; rw [hV,hE] at h3
    refine ⟨u,h1,h2,h3.trans ?_⟩
    have len : pl.length=ps.length := by rw [←hpl,List.length_map]
    rw [len]; dsimp [τ]
    have hp1 : (0:ℝ)<(ps.length:ℝ)+1 := by positivity
    field_simp [hp1.ne']
    nlinarith

end CW2.Grouped
