import CW2.CodeSwitchRows
import CW2.ApproxBridge
import CW2.PiecewiseAffine
import CW2.Deposition

noncomputable section
namespace CW2.Grouped
open CW2.CodeSwitch

/-- Data only: the semantic and compilation certificates are separate
theorems proved by the finite readout preparation. -/
structure GroupSpec where
  raw : ℝ→Point→Point
  amp : ℝ
  expected : ℕ→ℝ→ℝ
  cost : ℕ

def ampSum (ps : ℕ→GroupSpec) (n : ℕ) : ℝ := ∑ j∈Finset.range n, (ps j).amp
def valueSum (ps : ℕ→GroupSpec) (n i : ℕ) (p : ℝ) : ℝ := ∑ j∈Finset.range n,(ps j).expected i p
def costSum (ps : ℕ→GroupSpec) (n : ℕ) : ℕ := ∑ j∈Finset.range n,(ps j).cost

@[simp] theorem ampSum_zero (ps : ℕ→GroupSpec) : ampSum ps 0=0 := by simp [ampSum]
@[simp] theorem valueSum_zero (ps : ℕ→GroupSpec) (i : ℕ) (p : ℝ) : valueSum ps 0 i p=0 := by simp [valueSum]
@[simp] theorem costSum_zero (ps : ℕ→GroupSpec) : costSum ps 0=0 := by simp [costSum]
@[simp] theorem ampSum_step (ps : ℕ→GroupSpec) (n : ℕ) : ampSum ps (n+1)=ampSum ps n+(ps n).amp := by simp [ampSum,Finset.sum_range_succ]
@[simp] theorem valueSum_step (ps : ℕ→GroupSpec) (n i : ℕ) (p : ℝ) : valueSum ps (n+1) i p=valueSum ps n i p+(ps n).expected i p := by simp [valueSum,Finset.sum_range_succ]
@[simp] theorem costSum_step (ps : ℕ→GroupSpec) (n : ℕ) : costSum ps (n+1)=costSum ps n+(ps n).cost := by simp [costSum,Finset.sum_range_succ]

theorem ampSum_le {ps : ℕ→GroupSpec} (hA : ∀ g<7,0≤ (ps g).amp) {k n : ℕ} (hk : k≤ n) (hn : n≤ 7) : ampSum ps k≤ ampSum ps n := by
  unfold ampSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
  intro i hi _; exact hA i ((Finset.mem_range.mp hi).trans_le hn)

theorem ampSum_nonneg {ps : ℕ→GroupSpec} (hA : ∀ g<7,0≤ (ps g).amp) : 0≤ ampSum ps 7 := by
  simpa using ampSum_le hA (Nat.zero_le 7) (le_refl 7)

/-- Scan the group, undo all its marks, then switch to the next address.
There is no static correction until all seven groups have finished. -/
def groupRun (T : ℕ→ℝ→ℝ) (ps : ℕ→GroupSpec) (ε : ℝ) : ℕ→Point→Point
  | 0 => id
  | k+1 => liftQ (T k) ∘ ((ps k).raw ε ∘ groupRun T ps ε k)

theorem groupRun_compiles {α : ℝ} (ps : ℕ→GroupSpec) (T : ℕ→ℝ→ℝ) (ε : ℝ) (m n : ℕ)
    (hn : n≤ 7) (hTc : ∀g, Continuous (T g) ∧ Compiles α (2*m) (liftQ (T g)))
    (hraw : ∀ g<7, ApproxCompiles α (ps g).cost ((ps g).raw ε)) :
    ApproxCompiles α (costSum ps n+2*m*n) (groupRun T ps ε n) := by
  induction n with
  | zero =>
    simp only [costSum_zero,mul_zero,add_zero,groupRun]
    have h : Compiles α 0 id := compiles_id α
    exact approxCompiles_of_compiles h continuous_id
  | succ n ih =>
    have hc := approxCompiles_seq (ih (by omega)) (hraw n (by omega))
    have hT := approxCompiles_of_compiles (hTc n).2 (((hTc n).1.comp continuous_fst).prodMk continuous_snd)
    have h := approxCompiles_seq hc hT
    convert h using 1 <;> first | rfl | simp [costSum_step,Nat.mul_succ] <;> omega

/-- Every switch sees a point in its translation tube, with a single uniform
budget for all accumulated raw increments. -/
theorem groupRun_row (T : ℕ→ℝ→ℝ) (ps : ℕ→GroupSpec) (C : ℕ→ℕ→ℝ)
    (ε γ P r a tol : ℝ) (m i n : ℕ) (q p : ℝ)
    (hi : i≤ m) (hn : n≤ 7) (hε : 0≤ ε) (hA : ∀g<7,0≤ (ps g).amp)
    (hr : r/2≤ a) (hq : |q-C 0 i|+ε*ampSum ps 7≤ r/2)
    (hp : -γ/2≤ p) (hp' : p≤ P+γ/2)
    (hT : ∀ g i, i≤ m → ∀ v, |v|≤ a → T g (C g i+v)=C ((g+1)%7) i+v)
    (hrow : ∀ g<7, ∀ i≤ m, ∀ q p ε,
      |q-C g i|≤ r/2 → -γ/2≤ p → p≤ P+γ/2 → 0≤ ε → ε*ampSum ps 7≤ r/2 →
      ∃ u, (ps g).raw ε (q,p)=(q+ε*u,p) ∧ |u|≤ (ps g).amp ∧
        |u-(ps g).expected i p|≤ tol) :
    ∃ A : ℝ, groupRun T ps ε n (q,p)=(C (n%7) i+(q-C 0 i)+ε*A,p) ∧
      |A|≤ ampSum ps n ∧ |A-valueSum ps n i p|≤ (n:ℝ)*tol := by
  induction n with
  | zero => refine ⟨0,?_,?_,?_⟩ <;> simp [groupRun] <;> ring
  | succ n ih =>
    obtain ⟨A,hRun,hBound,hErr⟩ := ih (by omega)
    have hng : n<7 := by omega
    rw [Nat.mod_eq_of_lt hng] at hRun
    let z := C n i+(q-C 0 i)+ε*A
    have hqz : |z-C n i|≤ r/2 := by
      have he : z-C n i=(q-C 0 i)+ε*A := by dsimp [z]; ring
      rw [he]
      have hx := abs_add_le (q-C 0 i) (ε*A)
      rw [abs_mul,abs_of_nonneg hε] at hx
      have h1 := mul_le_mul_of_nonneg_left hBound hε
      have h2 := mul_le_mul_of_nonneg_left (ampSum_le hA (show n≤ 7 by omega) (le_refl 7)) hε
      linarith only [hx,h1,h2,hq]
    have hεA : ε*ampSum ps 7≤ r/2 := by linarith [abs_nonneg (q-C 0 i)]
    obtain ⟨u,hu,huBound,huErr⟩ := hrow n hng i hi z p ε hqz hp hp' hε hεA
    have hSumBound : |A+u|≤ ampSum ps (n+1) := by
      rw [ampSum_step]; exact (abs_add_le _ _).trans (add_le_add hBound huBound)
    have hTube : |(q-C 0 i)+ε*(A+u)|≤ a := by
      have hx := abs_add_le (q-C 0 i) (ε*(A+u))
      rw [abs_mul,abs_of_nonneg hε] at hx
      have h1 := mul_le_mul_of_nonneg_left hSumBound hε
      have h2 := mul_le_mul_of_nonneg_left (ampSum_le hA hn (le_refl 7)) hε
      linarith only [hx,h1,h2,hq,hr]
    refine ⟨A+u,?_,hSumBound,?_⟩
    · simp only [groupRun,Function.comp_apply,hRun]
      change liftQ (T n) ((ps n).raw ε (z,p))=_
      rw [hu]
      change (T n (z+ε*u),p)=_
      rw [show z+ε*u=C n i+((q-C 0 i)+ε*(A+u)) by dsimp [z];ring,
        hT n i hi _ hTube]
      apply Prod.ext <;> dsimp <;> ring
    · rw [valueSum_step,show A+u-(valueSum ps n i p+(ps n).expected i p)=
        (A-valueSum ps n i p)+(u-(ps n).expected i p) by ring]
      have ht := (abs_add_le _ _).trans (add_le_add hErr huErr)
      push_cast
      linarith

/-- Global exact inactivity on outward joins, not just near endpoints. -/
theorem groupRun_exterior (T : ℕ→ℝ→ℝ) (ps : ℕ→GroupSpec) (ε q p : ℝ)
    (hcycle : ∀ x, T 6 (T 5 (T 4 (T 3 (T 2 (T 1 (T 0 x))))))=x)
    (hraw : ∀ g<7,∀ q, (ps g).raw ε (q,p)=(q,p)) :
    groupRun T ps ε 7 (q,p)=(q,p) := by
  simp only [groupRun,Function.comp_apply,id,liftQ]
  rw [hraw 0 (by decide),hraw 1 (by decide),hraw 2 (by decide),hraw 3 (by decide),
    hraw 4 (by decide),hraw 5 (by decide),hraw 6 (by decide),hcycle]

/-- A single final static correction, with the ideal raw group maps. -/
def groupedScanner (T : ℕ→ℝ→ℝ) (ps : ℕ→GroupSpec) (base : HingeSum) (ε : ℝ) : Point→Point :=
  shearX (base.scale ε).run ∘ groupRun T ps ε 7

theorem groupedScanner_compiles {α : ℝ} (ha : 0< α) (hb : α<1)
    (T : ℕ→ℝ→ℝ) (ps : ℕ→GroupSpec) (base : HingeSum) (ε : ℝ) (m : ℕ)
    (hTc : ∀g, Continuous (T g) ∧ Compiles α (2*m) (liftQ (T g)))
    (hraw : ∀ g<7, ApproxCompiles α (ps g).cost ((ps g).raw ε)) :
    ApproxCompiles α (costSum ps 7+14*m+2*base.knots.length) (groupedScanner T ps base ε) := by
  have h1 := groupRun_compiles ps T ε m 7 le_rfl hTc hraw
  have h2 := approxCompiles_of_compiles (compiles_shearX ha hb (base.scale ε)) (by
    unfold shearX; fun_prop)
  have h := approxCompiles_seq h1 h2
  rw [HingeSum.scale_length] at h
  convert h using 1 <;> simp [groupedScanner,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem groupedScanner_exterior (T : ℕ→ℝ→ℝ) (ps : ℕ→GroupSpec) (base : HingeSum) (ε q p : ℝ)
    (hcycle : ∀ x, T 6 (T 5 (T 4 (T 3 (T 2 (T 1 (T 0 x))))))=x)
    (hraw : ∀ g<7,∀ q, (ps g).raw ε (q,p)=(q,p)) (hbase : base.run p=0) :
    groupedScanner T ps base ε (q,p)=(q,p) := by
  simp [groupedScanner,groupRun_exterior T ps ε q p hcycle hraw,shearX,HingeSum.run_scale,hbase]

theorem groupedScanner_row (T : ℕ→ℝ→ℝ) (ps : ℕ→GroupSpec) (C : ℕ→ℕ→ℝ) (base : HingeSum)
    (ε γ P r a tol B U es : ℝ) (m i : ℕ) (q p : ℝ)
    (hi : i≤ m) (hε : 0≤ ε) (hA : ∀g<7,0≤ (ps g).amp)
    (hr : r/2≤ a) (hq : |q-C 0 i|+ε*ampSum ps 7≤ r/2)
    (hp : -γ/2≤ p) (hp' : p≤ P+γ/2)
    (hT : ∀ g i, i≤ m → ∀ v, |v|≤ a → T g (C g i+v)=C ((g+1)%7) i+v)
    (hrow : ∀ g<7, ∀ i≤ m, ∀ q p ε,
      |q-C g i|≤ r/2 → -γ/2≤ p → p≤ P+γ/2 → 0≤ ε → ε*ampSum ps 7≤ r/2 →
      ∃ u, (ps g).raw ε (q,p)=(q+ε*u,p) ∧ |u|≤ (ps g).amp ∧
        |u-(ps g).expected i p|≤ tol)
    (hbase : |base.run p|≤ B) (hstatic : |valueSum ps 7 i p+base.run p-U|≤ es) :
    ∃ A, groupedScanner T ps base ε (q,p)=(q+ε*A,p) ∧ |A|≤ ampSum ps 7+B ∧ |A-U|≤ 7*tol+es := by
  obtain ⟨A,hRun,hAb,hAe⟩ := groupRun_row T ps C ε γ P r a tol m i 7 q p hi le_rfl hε hA hr hq hp hp' hT hrow
  norm_num at hRun
  norm_num only [Nat.cast_ofNat] at hAe
  refine ⟨A+base.run p,?_,(abs_add_le _ _).trans (add_le_add hAb hbase),?_⟩
  · simp only [groupedScanner,Function.comp_apply,hRun,shearX,HingeSum.run_scale]
    apply Prod.ext <;> dsimp <;> ring
  · rw [show A+base.run p-U=(A-valueSum ps 7 i p)+(valueSum ps 7 i p+base.run p-U) by ring]
    exact (abs_add_le _ _).trans (add_le_add hAe hstatic)

end CW2.Grouped
