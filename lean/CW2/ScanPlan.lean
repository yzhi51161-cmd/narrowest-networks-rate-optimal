import CW2.PassReady

noncomputable section
namespace CW2

/-- A concrete pass: geometry, finite digit word and signs stored in the rows. -/
structure ScanSpec where
  blocks : ℕ
  scale : ℝ
  offset : ℝ
  amp : ℝ
  marks : ℕ → ℝ
  signs : ℕ → ℕ → ℝ
  word : List Readout.Digit

def ScanSpec.hat (t : ScanSpec) (γ : ℝ) :=
  (teeth t.scale t.offset (t.scale-γ) t.blocks).scale (2*t.amp)
def ScanSpec.marker (t : ScanSpec) (γ : ℝ) :=
  CW2.marker t.scale (γ/4) t.marks (t.blocks-1)
def ScanSpec.B (t : ScanSpec) : ℝ := 2*|t.amp| * (t.blocks:ℝ)
def ScanSpec.value (t : ScanSpec) (γ : ℝ) (i : ℕ) (p : ℝ) :=
  bitPlane t.scale t.offset (t.scale-γ) t.amp t.blocks (t.signs i) p
def ScanSpec.cost (t : ScanSpec) : ℕ := 8*t.word.length+26*t.blocks

/-- This predicate contains only elementary finite geometric and digit facts.
It is discharged by the explicit cell-pass and address constructors. -/
def ScanSpec.Valid (t : ScanSpec) (n : ℕ) (pmax : ℝ) (code : ℕ→ℝ) : Prop :=
  0 < t.blocks ∧ 1 ≤ t.scale ∧
  3*t.scale/2 ≤ t.offset ∧ t.offset ≤ 5*t.scale/2 ∧
  edge t.scale t.blocks=pmax ∧
  (∀ i < n, ∀ j < t.blocks, Readout.regular t.word (code i+t.marks j)) ∧
  (∀ i < n, ∀ j < t.blocks, Readout.slope t.word (code i+t.marks j)=t.signs i j) ∧
  (∀ i < n, ∀ j < t.blocks, t.signs i j=1 ∨ t.signs i j= -1)

structure PlannedPass where
  spec : ScanSpec
  θ : ℝ

def PlannedPass.map (t : PlannedPass) (γ ε : ℝ) : Point → Point :=
  readPass (t.spec.marker γ) (t.spec.hat γ) t.θ (t.spec.scale/2) ε t.spec.word

theorem PlannedPass.compiles {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (t : PlannedPass) (ht : 0 < t.θ) (γ ε : ℝ) :
    Compiles α t.spec.cost (t.map γ ε) := by
  have h := compiles_readPass ha hb ht.ne' (t.spec.marker γ) (t.spec.hat γ)
    (t.spec.scale/2) ε t.spec.word
  apply compiles_mono h
  simp [ScanSpec.cost,ScanSpec.marker,ScanSpec.hat]
  omega

/-- Prepare all radii and angles before the loader scale is chosen. At this
stage no assumption about any input compact set is made. -/
theorem prepare_scan (ps : List ScanSpec) (n : ℕ) (P γ tol : ℝ) (code : ℕ→ℝ)
    (hg : 0 < γ) (hg' : γ < 1) (htol : 0 < tol)
    (hvalid : ∀ t∈ps, t.Valid n P code) :
    ∃ plan : List PlannedPass, plan.map PlannedPass.spec=ps ∧
      ∃ radius : ℝ, 0 < radius ∧
      (∀ t∈plan, 0 < t.θ) ∧
      (∀ t∈plan, ∀ q p ε : ℝ,
        (|p| ≤ γ/2 ∨ |p-P| ≤ γ/2) → t.map γ ε (q,p)=(q,p)) ∧
      (∀ t∈plan, ∀ i < n, ∀ q p ε : ℝ,
        |q-code i| ≤ radius/2 → -γ/2 ≤ p → p ≤ P+γ/2 →
        0 ≤ ε → ε*t.spec.B ≤ radius/2 →
        ∃ u : ℝ, t.map γ ε (q,p)=(q+ε*u,p) ∧ |u| ≤ 2*t.spec.B ∧
          |u-t.spec.value γ i p| ≤ tol) := by
  induction ps with
  | nil => exact ⟨[],rfl,1,zero_lt_one,by simp,by simp,by simp⟩
  | cons t ps ih =>
    have ht := hvalid t (by simp)
    obtain ⟨hm,ha,ho,ho',hP,hr,hs,hpm⟩ := ht
    obtain ⟨r,θ,hr0,hθ,hguard,hrow⟩ := prepare_pass n t.blocks hm t.scale t.offset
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
        rcases hp with hp | hp
        · exact hguard q p ε 0 (Nat.zero_le _) (by simpa [edge] using hp)
        · exact hguard q p ε t.blocks le_rfl (by simpa [hP] using hp)
      · exact hg' a e q p ε hp
    · intro a ha' i hi q p ε hq hp hp' he hB
      rcases List.mem_cons.mp ha' with e | e
      · subst a
        change ε*(2*|t.amp| * (t.blocks:ℝ)) ≤ radius/2 at hB
        exact hrow i hi q p ε (by linarith) hp (by simpa [hP] using hp') he (by linarith)
      · exact hrow' a e i hi q p ε (by linarith) hp hp' he (by linarith)

def scanner (pl : List PlannedPass) (γ ε : ℝ) : Point→Point :=
  runWord (pl.map fun a => ⟨a.spec.cost,a.map γ ε⟩)
def scannerCost (ps : List ScanSpec) : ℕ := (ps.map ScanSpec.cost).sum
def scannerAmplitude (ps : List ScanSpec) : ℝ := (ps.map fun t => 2*t.B).sum
def scannerValue (ps : List ScanSpec) (γ : ℝ) (i : ℕ) (p : ℝ) : ℝ :=
  (ps.map fun t => t.value γ i p).sum

theorem compiles_scanner {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (pl : List PlannedPass) (hθ : ∀ t∈pl, 0 < t.θ) (γ ε : ℝ) :
    Compiles α (scannerCost (pl.map PlannedPass.spec)) (scanner pl γ ε) := by
  have h := compiles_word (pl.map fun a => (⟨a.spec.cost,a.map γ ε⟩ : MapWord))
    (by intro a ha'; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha'
        exact t.compiles ha hb (hθ t ht) γ ε)
  simpa [scanner,scannerCost,wordCost,List.map_map,Function.comp_def] using h

theorem scanner_at_end (pl : List PlannedPass) (γ ε q p : ℝ)
    (h : ∀ t∈pl, t.map γ ε (q,p)=(q,p)) :
    scanner pl γ ε (q,p)=(q,p) := by
  induction pl with
  | nil => rfl
  | cons t pl ih =>
    simp only [scanner,List.map_cons,runWord]
    rw [h t (by simp)]
    exact ih (fun t ht => h t (by simp [ht]))

private theorem applySteps_scanner (pl : List PlannedPass) (γ ε tol : ℝ) (i : ℕ) (p : ℝ) (z : Point) :
    applySteps (pl.map fun t => (⟨t.map γ ε,t.spec.value γ i p,2*t.spec.B,tol⟩ : DepositStep)) z=
      scanner pl γ ε z := by
  induction pl generalizing z with
  | nil => rfl
  | cons t pl ih => exact ih _

theorem scanner_row (pl : List PlannedPass) (C p q radius γ ε tol : ℝ) (i : ℕ)
    (hε : 0 ≤ ε)
    (hin : |q-C|+ε*scannerAmplitude (pl.map PlannedPass.spec) ≤ radius/2)
    (hrow : ∀ t∈pl, ∀ x : ℝ, |x-C| ≤ radius/2 →
      ∃ u : ℝ, t.map γ ε (x,p)=(x+ε*u,p) ∧
        |u| ≤ 2*t.spec.B ∧ |u-t.spec.value γ i p| ≤ tol) :
    ∃ A : ℝ, scanner pl γ ε (q,p)=(q+ε*A,p) ∧
      |A| ≤ scannerAmplitude (pl.map PlannedPass.spec) ∧
      |A-scannerValue (pl.map PlannedPass.spec) γ i p| ≤ (pl.length:ℝ)*tol := by
  let l := pl.map fun t => (⟨t.map γ ε,t.spec.value γ i p,2*t.spec.B,tol⟩ : DepositStep)
  have hA : sumAmplitude l=scannerAmplitude (pl.map PlannedPass.spec) := by
    simp [sumAmplitude,scannerAmplitude,l,List.map_map,Function.comp_def]
  have hV : sumTarget l=scannerValue (pl.map PlannedPass.spec) γ i p := by
    simp [sumTarget,scannerValue,l,List.map_map,Function.comp_def]
  have hE : sumError l=(pl.length:ℝ)*tol := by
    simp [sumError,l,List.map_map,Function.comp_def]
  have hl : ∀ a∈l, 0 ≤ a.amplitude := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    simp [ScanSpec.B]; positivity
  have hh : ∀ a∈l, ∀ x : ℝ, |x-C| ≤ radius/2 →
      ∃ u : ℝ, a.f (x,p)=(x+ε*u,p) ∧ |u| ≤ a.amplitude ∧ |u-a.target| ≤ a.error := by
    intro a ha x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact hrow t ht x hx
  obtain ⟨A,hA0,hA1,hA2⟩ := steps_exact_horizontal l C p q ε (radius/2) hε hl
    (by rw [hA]; exact hin) hh
  have heq (z : Point) : applySteps l z=scanner pl γ ε z :=
    applySteps_scanner pl γ ε tol i p z
  rw [heq] at hA0
  exact ⟨A,hA0,by simpa only [hA] using hA1,by simpa only [hV,hE] using hA2⟩

end CW2
