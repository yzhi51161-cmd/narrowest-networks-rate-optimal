import CW2.NetworkBridge
import CW2.Ready
import CW2.Teeth
import CW2.Polyline

noncomputable section
namespace CW2

/-- One pass acts by honest shears and a reversible tent word. -/
def readPass (m h : HingeSum) (θ lam ε : ℝ) (ds : List Readout.Digit) : Point → Point :=
  shearX (meanCorrection (h.scale ε) lam).run ∘
    marked m.run (Readout.deposition θ lam ε ds h.run)

theorem compiles_readPass {α θ : ℝ} (ha : 0 < α) (hb : α < 1) (ht : θ ≠ 0)
    (m h : HingeSum) (lam ε : ℝ) (ds : List Readout.Digit) :
    Compiles α (8*ds.length+4*m.knots.length+6*h.knots.length)
      (readPass m h θ lam ε ds) := by
  have h1 := compiles_shearX ha hb m
  have h2 := readout_deposition_compiles ha hb ht lam ε ds h
  have h3 := compiles_shearX ha hb (m.scale (-1))
  have h4 := compiles_shearX ha hb (meanCorrection (h.scale ε) lam)
  have hc := compiles_seq (compiles_seq (compiles_seq h1 h2) h3) h4
  have he : shearX (m.scale (-1)).run = removeMark m.run := by
    funext z
    simp [shearX,removeMark,sub_eq_add_neg]
  rw [he] at hc
  simp only [HingeSum.scale_length,meanCorrection_knots] at hc
  convert hc using 1 <;> omega

/-- At every fold inside a guard the entire marked pass is identically the
identity. This is much stronger than a first order cancellation. -/
theorem readPass_off {θ : ℝ} (ht : 0 < θ) (m h : HingeSum)
    (lam ε b : ℝ) (ds : List Readout.Digit) (q p : ℝ)
    (hbound : |(Readout.disp θ lam ds 1 (q+m.run p,p)).2| ≤ b)
    (hlam : |lam| ≤ b)
    (hzero : ∀ v : ℝ, |v| ≤ b → h.run (p+v)=0) :
    readPass m h θ lam ε ds (q,p) = (q,p) := by
  have hshift : h.run (Readout.shift θ lam ds (q+m.run p,p)).2 = 0 := by
    rw [Readout.shift_as_delta ht]
    simp only [Readout.delta,one_mul]
    exact hzero _ hbound
  have hd := Readout.deposition_off ht lam ε ds h.run
    (q+m.run p,p) hshift
  have hm : marked m.run (Readout.deposition θ lam ε ds h.run) (q,p) = (q,p) := by
    apply marked_inactive
    simpa [shearX] using hd
  simp only [readPass,Function.comp_apply,hm,shearX,meanCorrection_run,
    HingeSum.run_scale,hzero lam hlam,hzero (-lam) (by simpa using hlam)]
  simp [sub_eq_add_neg,hzero (-lam) (by simpa using hlam)]

/-- A pass with a certified local translation deposits a horizontal increment
and preserves the phase exactly; the sign estimate is used only on this cylinder. -/
theorem readPass_on {θ : ℝ} (ht : 0 < θ) (m h : HingeSum)
    (lam ε : ℝ) (ds : List Readout.Digit) (q p : ℝ) (v : Point)
    (ha : Readout.disp θ lam ds 1 (q+m.run p,p) = v)
    (hb : Readout.disp θ lam ds 1 (q+m.run p+ε*h.run (p+v.2),p) = v) :
    readPass m h θ lam ε ds (q,p) =
      (q+ε*(h.run (p+v.2)-(h.run (p+lam)+h.run (p-lam))/2),p) := by
  have hd := Readout.deposition_on ht lam ε ds h.run (q+m.run p,p) v ha hb
  have hm : marked m.run (Readout.deposition θ lam ε ds h.run) (q,p) =
      bumpX (q,p) (ε*h.run (p+v.2)) := by
    apply marked_active
    simpa [shearX,bumpX] using hd
  simp only [readPass,Function.comp_apply,hm,shearX,bumpX,meanCorrection_run,HingeSum.run_scale]
  apply Prod.ext <;> dsimp <;> ring

theorem readPass_error (h : HingeSum) (p lam σ v : ℝ) (hσ : σ=1 ∨ σ= -1) :
    |h.run (p+v)-(h.run (p+lam)+h.run (p-lam))/2
        -(σ/2)*(h.run (p+lam)-h.run (p-lam))| ≤
       slopeBudget h * |v-σ*lam| := by
  rw [← symmetric_readout h.run p lam σ hσ]
  have he : h.run (p+v)-(h.run (p+lam)+h.run (p-lam))/2 -
      (h.run (p+σ*lam)-(h.run (p+lam)+h.run (p-lam))/2) =
      h.run (p+v)-h.run (p+σ*lam) := by ring
  rw [he]
  simpa only [add_sub_add_left_eq_sub] using h.lipschitz_est (p+v) (p+σ*lam)

theorem readPass_increment_bound (h : HingeSum) (M p v lam : ℝ)
    (hb : ∀ p, |h.run p| ≤ M) :
    |h.run (p+v)-(h.run (p+lam)+h.run (p-lam))/2| ≤ 2*M := by
  have h1 := abs_le.mp (hb (p+v))
  have h2 := abs_le.mp (hb (p+lam))
  have h3 := abs_le.mp (hb (p-lam))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A finite word of actual plane maps. The numeric cost is stored next to
each map, not as a hypothesis of the final approximation theorem. -/
structure MapWord where
  cost : ℕ
  map : Point → Point

def runWord : List MapWord → Point → Point
  | [], z => z
  | a::l,z => runWord l (a.map z)
def wordCost (l : List MapWord) : ℕ := (l.map MapWord.cost).sum

theorem compiles_word {α : ℝ} (l : List MapWord)
    (hc : ∀ a ∈ l, Compiles α a.cost a.map) :
    Compiles α (wordCost l) (runWord l) := by
  induction l with
  | nil => simpa [wordCost,runWord] using compiles_id α
  | cons a l ih =>
    exact compiles_seq (hc a (by simp)) (ih (fun b hb => hc b (by simp [hb])))

/-- Elementary numerical induction controlling successive exact horizontal
increments. Each bound is used only while the actual input remains in the
available cylinder. -/
structure DepositStep where
  f : Point → Point
  target : ℝ
  amplitude : ℝ
  error : ℝ

def applySteps : List DepositStep → Point → Point
  | [],z => z
  | a::l,z => applySteps l (a.f z)

def sumAmplitude (l : List DepositStep) := (l.map DepositStep.amplitude).sum
def sumError (l : List DepositStep) := (l.map DepositStep.error).sum
def sumTarget (l : List DepositStep) := (l.map DepositStep.target).sum

theorem steps_exact_horizontal (l : List DepositStep) (C p q ε radius : ℝ)
    (he : 0 ≤ ε)
    (hamp : ∀ a ∈ l, 0 ≤ a.amplitude)
    (hin : |q-C|+ε*sumAmplitude l ≤ radius)
    (hs : ∀ a ∈ l, ∀ x : ℝ, |x-C|≤radius →
      ∃ u : ℝ, a.f (x,p)=(x+ε*u,p) ∧ |u|≤a.amplitude ∧ |u-a.target|≤a.error) :
    ∃ A : ℝ, applySteps l (q,p)=(q+ε*A,p) ∧
      |A|≤sumAmplitude l ∧ |A-sumTarget l|≤sumError l := by
  induction l generalizing q with
  | nil => exact ⟨0,by simp [applySteps],by simp [sumAmplitude],by simp [sumError,sumTarget]⟩
  | cons a l ih =>
    have htail : ∀ b∈l, 0≤b.amplitude := fun b hb => hamp b (by simp [hb])
    have hsum : 0≤sumAmplitude l := by
      unfold sumAmplitude
      apply List.sum_nonneg
      intro b hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact htail c hc
    have hhead := hamp a (by simp)
    have hnon : 0 ≤ ε*(a.amplitude+sumAmplitude l) := mul_nonneg he (add_nonneg hhead hsum)
    change |q-C|+ε*(a.amplitude+sumAmplitude l)≤radius at hin
    have hq : |q-C|≤radius := (le_add_of_nonneg_right hnon).trans hin
    obtain ⟨u,hu,hua,hue⟩ := hs a (by simp) q hq
    have hb : |(q+ε*u)-C|+ε*sumAmplitude l ≤ radius := by
      have ht := abs_add_le (q-C) (ε*u)
      rw [abs_mul,abs_of_nonneg he] at ht
      have hm := mul_le_mul_of_nonneg_left hua he
      rw [mul_add] at hin
      rw [show q+ε*u-C=q-C+ε*u by ring]
      linarith
    obtain ⟨v,hv,hva,hve⟩ := ih (q+ε*u) htail hb
      (fun b hb x hx => hs b (by simp [hb]) x hx)
    refine ⟨u+v,?_,?_,?_⟩
    · rw [applySteps,hu,hv]; apply Prod.ext <;> dsimp <;> ring
    · exact (abs_add_le u v).trans (add_le_add hua hva)
    · change |u+v-(a.target+sumTarget l)|≤a.error+sumError l
      rw [show u+v-(a.target+sumTarget l)=(u-a.target)+(v-sumTarget l) by ring]
      exact (abs_add_le _ _).trans (add_le_add hue hve)

end CW2
