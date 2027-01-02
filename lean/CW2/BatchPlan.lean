import CW2.FastScanPlan
import CW2.MergeCoarse

noncomputable section
namespace CW2.Batch
open CW2.Fast

def rawCost (t : ScanSpec) : ℕ := 4*t.word.length+14*t.blocks

def rawMap (t : Fast.PlannedPass) (α γ ε : ℝ) : Point → Point :=
  marked (t.spec.marker γ).run
    (FastReadout.deposition α t.θ (t.spec.scale/2) ε t.spec.word (t.spec.hat γ).run)

def correction (t : ScanSpec) (γ : ℝ) : HingeSum :=
  meanCorrection (t.hat γ) (t.scale/2)

theorem correction_scaled (t : ScanSpec) (γ ε p : ℝ) :
    (meanCorrection ((t.hat γ).scale ε) (t.scale/2)).run p = ε*(correction t γ).run p := by
  simp only [correction,meanCorrection_run,HingeSum.run_scale]; ring

theorem corrected_eq (t : Fast.PlannedPass) (α γ ε : ℝ) (z : Point) :
    t.map α γ ε z = shearX ((correction t.spec γ).scale ε).run (rawMap t α γ ε z) := by
  simp [Fast.PlannedPass.map,Fast.readPass,rawMap,shearX,correction_scaled,HingeSum.run_scale]

theorem raw_from_corrected (t : Fast.PlannedPass) (α γ ε q p u : ℝ)
    (h : t.map α γ ε (q,p)=(q+ε*u,p)) :
    rawMap t α γ ε (q,p)=(q+ε*(u-(correction t.spec γ).run p),p) := by
  rw [corrected_eq] at h
  have hp := congrArg Prod.snd h
  have hq := congrArg Prod.fst h
  simp only [shearX,HingeSum.run_scale] at hp hq
  apply Prod.ext
  · dsimp
    rw [hp] at hq
    rw [show q+ε*(u-(correction t.spec γ).run p)=q+ε*u-ε*(correction t.spec γ).run p by ring]
    linarith
  · exact hp

theorem compiles_raw {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (t : Fast.PlannedPass) (ht : 0 < t.θ) (γ ε : ℝ) :
    Compiles α (rawCost t.spec) (rawMap t α γ ε) := by
  let m := t.spec.marker γ
  let h := t.spec.hat γ
  have h1 := compiles_shearX ha hb m
  have h2 := FastReadout.deposition_compiles (θ:=t.θ) ha hb (t.spec.scale/2) ε t.spec.word h
  have h3 := compiles_shearX ha hb (m.scale (-1))
  have hc := compiles_seq (compiles_seq h1 h2) h3
  have he : shearX (m.scale (-1)).run = removeMark m.run := by
    funext z; simp [shearX,removeMark,sub_eq_add_neg]
  rw [he] at hc
  simp only [HingeSum.scale_length] at hc
  apply compiles_mono (show Compiles α _ (rawMap t α γ ε) from hc)
  simp [rawCost,m,h,ScanSpec.marker,ScanSpec.hat]
  omega

def rawScanner (pl : List Fast.PlannedPass) (α γ ε : ℝ) : Point→Point :=
  runWord (pl.map fun a => ⟨rawCost a.spec,rawMap a α γ ε⟩)

def correctionSum (ps : List ScanSpec) (γ : ℝ) : HingeSum :=
  ps.foldr (fun t h => (correction t γ).plus h) ⟨0,0,[]⟩

@[simp] theorem correctionSum_run (ps : List ScanSpec) (γ p : ℝ) :
    (correctionSum ps γ).run p=(ps.map fun t => (correction t γ).run p).sum := by
  induction ps with
  | nil => simp [correctionSum,HingeSum.run,hingeTerms]
  | cons t ts ih =>
    change ((correction t γ).plus (correctionSum ts γ)).run p = _
    rw [HingeSum.run_plus,ih]
    rfl

theorem correctionSum_support (ps : List ScanSpec) (γ : ℝ) (base : HingeSum)
    (hs : ∀ t∈ps, ∀ x∈(correction t γ).knots.map Prod.fst, x∈base.knots.map Prod.fst) :
    ∀ x∈(correctionSum ps γ).knots.map Prod.fst, x∈base.knots.map Prod.fst := by
  induction ps with
  | nil => simp [correctionSum]
  | cons t ts ih =>
    intro x hx
    simp only [correctionSum,List.foldr_cons,HingeSum.plus,List.map_append,List.mem_append] at hx
    rcases hx with hx|hx
    · exact hs t List.mem_cons_self x hx
    · exact ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)) x hx

def totalCorrection (ps : List ScanSpec) (γ : ℝ) (base : HingeSum) : HingeSum :=
  (base.scale 0).merge (correctionSum ps γ)

@[simp] theorem totalCorrection_run (ps : List ScanSpec) (γ : ℝ) (base : HingeSum) (p : ℝ) :
    (totalCorrection ps γ base).run p=(ps.map fun t => (correction t γ).run p).sum := by
  simp [totalCorrection]

theorem totalCorrection_length (ps : List ScanSpec) (γ : ℝ) (base : HingeSum)
    (hs : ∀ t∈ps, ∀ x∈(correction t γ).knots.map Prod.fst, x∈base.knots.map Prod.fst) :
    (totalCorrection ps γ base).knots.length=base.knots.length := by
  unfold totalCorrection
  rw [HingeSum.merge_length]
  · simp
  · simpa using correctionSum_support ps γ base hs

def scanner (pl : List Fast.PlannedPass) (base : HingeSum) (α γ ε : ℝ) : Point→Point :=
  shearX ((totalCorrection (pl.map Fast.PlannedPass.spec) γ base).scale ε).run ∘ rawScanner pl α γ ε

def scannerCost (ps : List ScanSpec) : ℕ := (ps.map rawCost).sum

theorem compiles_scanner {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (pl : List Fast.PlannedPass) (base : HingeSum) (hθ : ∀ t∈pl, 0 < t.θ) (γ ε : ℝ)
    (hs : ∀ t∈pl.map Fast.PlannedPass.spec, ∀ x∈(correction t γ).knots.map Prod.fst, x∈base.knots.map Prod.fst) :
    Compiles α (scannerCost (pl.map Fast.PlannedPass.spec)+2*base.knots.length) (scanner pl base α γ ε) := by
  have h := compiles_word (pl.map fun a => (⟨rawCost a.spec,rawMap a α γ ε⟩ : MapWord))
    (by intro a ha'; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha'
        exact compiles_raw ha hb t (hθ t ht) γ ε)
  have h' := compiles_shearX ha hb ((totalCorrection (pl.map Fast.PlannedPass.spec) γ base).scale ε)
  have hh := compiles_seq h h'
  simpa [scanner,rawScanner,scannerCost,wordCost,List.map_map,Function.comp_def,totalCorrection_length _ _ _ hs] using hh

private theorem rawScanner_at_end (α : ℝ) (pl : List Fast.PlannedPass) (γ ε q p : ℝ)
    (h : ∀ t∈pl, t.map α γ ε (q,p)=(q,p))
    (hh : ∀ t∈pl, ∀ x, t.map α γ ε (x,p)=(x,p)) :
    rawScanner pl α γ ε (q,p)=(q-ε*((pl.map fun t => (correction t.spec γ).run p).sum),p) := by
  clear h
  induction pl generalizing q with
  | nil => simp [rawScanner,runWord]
  | cons t pl ih =>
    simp only [rawScanner,List.map_cons,runWord]
    rw [raw_from_corrected t α γ ε q p 0 (by simpa using hh t List.mem_cons_self q)]
    change rawScanner pl α γ ε (q+ε*(0-(correction t.spec γ).run p),p)=_
    rw [ih _ (fun z hz => hh z (List.mem_cons_of_mem _ hz))]
    simp; ring_nf

theorem scanner_at_end (α : ℝ) (pl : List Fast.PlannedPass) (base : HingeSum) (γ ε q p : ℝ)
    (h : ∀ t∈pl, ∀ x, t.map α γ ε (x,p)=(x,p)) :
    scanner pl base α γ ε (q,p)=(q,p) := by
  simp [scanner,rawScanner_at_end α pl γ ε q p (fun t ht => h t ht q) h,shearX,List.map_map,Function.comp_def]

theorem correction_bound (t : ScanSpec) (γ p : ℝ) (h : γ<t.scale) :
    |(correction t γ).run p|≤t.B := by
  have hH (q : ℝ) : |(t.hat γ).run q|≤t.B := by
    have ht := teeth_bounds t.scale t.offset (by linarith : 0<t.scale-γ) t.blocks q
    simp only [ScanSpec.hat,HingeSum.run_scale,abs_mul,abs_of_nonneg ht.1,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2),ScanSpec.B]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  rw [correction,meanCorrection_run,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  apply (div_le_iff₀ (by norm_num)).2
  have hh := abs_add_le ((t.hat γ).run (p+t.scale/2)) ((t.hat γ).run (p-t.scale/2))
  linarith [hH (p+t.scale/2),hH (p-t.scale/2)]

private theorem applySteps_raw (α : ℝ) (pl : List Fast.PlannedPass) (γ ε tol : ℝ)
    (i : ℕ) (p : ℝ) (z : Point) :
    applySteps (pl.map fun t =>
      (⟨rawMap t α γ ε,t.spec.value γ i p-(correction t.spec γ).run p,4*t.spec.B,tol⟩ : DepositStep)) z =
      rawScanner pl α γ ε z := by
  induction pl generalizing z with
  | nil => rfl
  | cons t pl ih => exact ih _

theorem scanner_row (α : ℝ) (pl : List Fast.PlannedPass) (base : HingeSum) (C p q radius γ ε tol : ℝ) (i : ℕ)
    (hε : 0 ≤ ε)
    (hscale : ∀ t∈pl, γ<t.spec.scale)
    (hin : |q-C|+ε*(2*scannerAmplitude (pl.map Fast.PlannedPass.spec))≤radius/2)
    (hrow : ∀ t∈pl, ∀ x : ℝ, |x-C| ≤ radius/2 →
      ∃ u : ℝ, t.map α γ ε (x,p)=(x+ε*u,p) ∧
        |u| ≤ 2*t.spec.B ∧ |u-t.spec.value γ i p| ≤ tol) :
    ∃ A : ℝ, scanner pl base α γ ε (q,p)=(q+ε*A,p) ∧
      |A| ≤ 3*scannerAmplitude (pl.map Fast.PlannedPass.spec) ∧
      |A-scannerValue (pl.map Fast.PlannedPass.spec) γ i p| ≤ (pl.length:ℝ)*tol := by
  let l := pl.map fun t =>
      (⟨rawMap t α γ ε,t.spec.value γ i p-(correction t.spec γ).run p,4*t.spec.B,tol⟩ : DepositStep)
  let c := (pl.map fun t => (correction t.spec γ).run p).sum
  have hA : sumAmplitude l=2*scannerAmplitude (pl.map Fast.PlannedPass.spec) := by
    simp only [sumAmplitude,scannerAmplitude,l,List.map_map,Function.comp_def]
    have heq : (fun t : Fast.PlannedPass => 4*t.spec.B) = fun t => 2*(2*t.spec.B) := by funext t; ring
    rw [heq,List.sum_map_mul_left]
  have hV : sumTarget l=scannerValue (pl.map Fast.PlannedPass.spec) γ i p-c := by
    simp only [sumTarget,scannerValue,l,c,List.map_map,Function.comp_def]
    have aux (xs : List Fast.PlannedPass) :
        (xs.map fun t => t.spec.value γ i p-(correction t.spec γ).run p).sum =
          (xs.map fun t => t.spec.value γ i p).sum-(xs.map fun t => (correction t.spec γ).run p).sum := by
      induction xs with
      | nil => simp
      | cons t xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
    exact aux pl
  have hE : sumError l=(pl.length:ℝ)*tol := by
    simp [sumError,l,List.map_map,Function.comp_def]
  have hc : |c|≤scannerAmplitude (pl.map Fast.PlannedPass.spec) := by
    have aux (xs : List Fast.PlannedPass) (hsc : ∀ t∈xs, γ<t.spec.scale) :
        |(xs.map fun t => (correction t.spec γ).run p).sum|≤scannerAmplitude (xs.map Fast.PlannedPass.spec) := by
      induction xs with
      | nil => simp [scannerAmplitude]
      | cons t ps ih =>
        have hB := correction_bound t.spec γ p (hsc t (by simp))
        have ht : 0≤t.spec.B := by unfold ScanSpec.B; positivity
        have hi := ih (fun z hz => hsc z (by simp [hz]))
        simp only [List.map_cons,List.sum_cons,scannerAmplitude] at *
        exact (abs_add_le _ _).trans (by linarith)
    exact aux pl hscale
  have hl : ∀ a∈l, 0 ≤ a.amplitude := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    simp [ScanSpec.B]; positivity
  have hh : ∀ a∈l, ∀ x : ℝ, |x-C| ≤ radius/2 →
      ∃ u : ℝ, a.f (x,p)=(x+ε*u,p) ∧ |u| ≤ a.amplitude ∧ |u-a.target| ≤ a.error := by
    intro a ha x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,hu,hub,hue⟩ := hrow t ht x hx
    have hcb := correction_bound t.spec γ p (hscale t ht)
    have hB : 0≤t.spec.B := by unfold ScanSpec.B; positivity
    refine ⟨u-(correction t.spec γ).run p,raw_from_corrected t α γ ε x p u hu,?_,?_⟩
    · have htriangle := abs_sub_le u 0 ((correction t.spec γ).run p)
      simp only [sub_zero,zero_sub,abs_neg] at htriangle
      exact htriangle.trans (by dsimp; linarith)
    · dsimp; convert hue using 2 <;> ring
  obtain ⟨A,hA0,hA1,hA2⟩ := steps_exact_horizontal l C p q ε (radius/2) hε hl
    (by rw [hA]; exact hin) hh
  have heq (z : Point) : applySteps l z=rawScanner pl α γ ε z := applySteps_raw α pl γ ε tol i p z
  rw [heq] at hA0
  refine ⟨A+c,?_,?_,?_⟩
  · simp [scanner,hA0,shearX,List.map_map,Function.comp_def,c]; ring
  · rw [hA] at hA1
    exact (abs_add_le _ _).trans (by linarith)
  · rw [hV,hE] at hA2
    convert hA2 using 2 <;> ring

end CW2.Batch
