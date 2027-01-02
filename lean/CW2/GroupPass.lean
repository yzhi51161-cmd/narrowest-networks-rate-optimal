import CW2.PeriodicCombCore
import CW2.FastScanPlanOuter

noncomputable section
namespace CW2.Grouped
open scoped BigOperators

def hat (t : ScanSpec) (γ : ℝ) : HingeSum :=
  (altTeeth t.scale t.offset (t.scale-γ) t.blocks).scale (2*t.amp)

def signedAtom (a off r amp : ℝ) (m : ℕ) (sgn : ℕ→ℝ) (p : ℝ) : ℝ :=
  ∑ j∈Finset.range m, amp*sgn j*altSign j*
    (tooth (edge a j+altOff a off j) r (p+a/2)-tooth (edge a j+altOff a off j) r (p-a/2))

def signedValue (t : ScanSpec) (γ : ℝ) (i : ℕ) (p : ℝ) : ℝ :=
  signedAtom t.scale t.offset (t.scale-γ) t.amp t.blocks (t.signs i) p

def rawValue (t : ScanSpec) (γ : ℝ) (i : ℕ) (p : ℝ) : ℝ :=
  signedValue t γ i p - (meanCorrection (hat t γ) (t.scale/2)).run p

def rawPass (t : Fast.PlannedPass) (α γ ε : ℝ) : Point→Point :=
  marked (t.spec.marker γ).run (FastReadout.deposition α t.θ (t.spec.scale/2) ε t.spec.word (hat t.spec γ).run)

theorem abs_altTeeth {r : ℝ} (hr : 0 < r) (a off : ℝ) (m : ℕ) (p : ℝ) :
    |(altTeeth a off r m).run p| ≤ (m:ℝ) := by
  induction m with
  | zero => simp [altTeeth,HingeSum.run,hingeTerms]
  | succ m ih =>
    rw [altTeeth,HingeSum.run_plus,HingeSum.run_scale,toothSpline_run hr]
    have h := tooth_bounds hr (edge a m+altOff a off m) p
    apply (abs_add_le _ _).trans
    rw [abs_mul,altSign_abs,one_mul,abs_of_nonneg h.1,Nat.cast_succ]
    linarith [h.2]

private theorem signed_shift_zero {a off γ p v : ℝ} (j u : ℕ)
    (hg : 0 < γ) (hga : γ < a) (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : |p-edge a j| ≤ γ/2) (hv : |v| ≤ a/2+γ/4) :
    tooth (edge a u+altOff a off u) (a-γ) (p+v)=0 := by
  have ha : 0 ≤ a := by linarith
  obtain ⟨hio,hio'⟩ := altOff_bounds (a:=a) ho ho' (by linarith) (by linarith) u
  obtain ⟨hp1,hp2⟩ := abs_le.mp hp
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  by_cases h : u < j
  · have he := edge_mono ha (show u+1 ≤ j by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith); linarith
  · have he := edge_mono ha (show j ≤ u by omega)
    apply tooth_left (by linarith); linarith

private theorem signed_other_zero {a off γ p v : ℝ} (j u : ℕ) (hne : u≠j)
    (hg : 0 < γ) (hga : γ < a) (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : edge a j ≤ p) (hp' : p ≤ edge a (j+1)) (hv : |v| ≤ a/2+γ/4) :
    tooth (edge a u+altOff a off u) (a-γ) (p+v)=0 := by
  have ha : 0 ≤ a := by linarith
  obtain ⟨hio,hio'⟩ := altOff_bounds (a:=a) ho ho' (by linarith) (by linarith) u
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  rcases lt_or_gt_of_ne hne with h|h
  · have he := edge_mono ha (show u+1 ≤ j by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith); linarith
  · have he := edge_mono ha (show j+1 ≤ u by omega)
    apply tooth_left (by linarith); linarith

theorem signedAtom_guard {a off γ p : ℝ} (m j : ℕ) (amp : ℝ) (sgn : ℕ→ℝ)
    (hg : 0 < γ) (hga : γ < a) (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : |p-edge a j| ≤ γ/2) : signedAtom a off (a-γ) amp m sgn p=0 := by
  have hv : |a/2| ≤ a/2+γ/4 := by rw [abs_of_nonneg (by linarith)]; linarith
  unfold signedAtom
  apply Finset.sum_eq_zero
  intro u hu
  rw [signed_shift_zero j u hg hga ho ho' hp hv,sub_eq_add_neg p,
    signed_shift_zero j u hg hga ho ho' hp (by simpa using hv : |-(a/2)| ≤ a/2+γ/4)]
  ring

theorem signedAtom_on {a off γ p : ℝ} (m j : ℕ) (amp : ℝ) (sgn : ℕ→ℝ)
    (hj : j < m) (hg : 0 < γ) (hga : γ < a) (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : edge a j ≤ p) (hp' : p ≤ edge a (j+1)) :
    signedAtom a off (a-γ) amp m sgn p = amp*sgn j*altSign j*
    (tooth (edge a j+altOff a off j) (a-γ) (p+a/2)-tooth (edge a j+altOff a off j) (a-γ) (p-a/2)) := by
  have hv : |a/2| ≤ a/2+γ/4 := by rw [abs_of_nonneg (by linarith)]; linarith
  unfold signedAtom
  apply Finset.sum_eq_single j
  · intro u hu hne
    rw [signed_other_zero j u hne hg hga ho ho' hp hp' hv,sub_eq_add_neg p,
      signed_other_zero j u hne hg hga ho ho' hp hp' (by simpa using hv : |-(a/2)| ≤ a/2+γ/4)]
    ring
  · intro h; exact (h (Finset.mem_range.mpr hj)).elim

theorem prepare_signed_pass {α : ℝ} (hα : 0 < α) (hα1 : α <1) (t : ScanSpec)
    (n : ℕ) (P γ tol : ℝ) (code : ℕ→ℝ)
    (hg : 0 < γ) (hγ : γ <1) (htol : 0 < tol) (hvalid : t.Valid n P code) :
    ∃ radius θ : ℝ, 0 < radius ∧ 0 < θ ∧
      (∀ q p ε : ℝ, (p ≤ γ/2 ∨ P-γ/2 ≤ p) →
        rawPass ⟨t,θ⟩ α γ ε (q,p)=(q,p)) ∧
      (∀ i < n, ∀ q p ε : ℝ, |q-code i| ≤ radius/2 → -γ/2 ≤ p → p ≤ P+γ/2 →
        0 ≤ ε → ε*t.B ≤ radius/2 → ∃ u : ℝ, rawPass ⟨t,θ⟩ α γ ε (q,p)=(q+ε*u,p) ∧
          |u| ≤ t.B ∧ |u-rawValue t γ i p| ≤ tol) := by
  obtain ⟨hm,ha1,ho,ho',hP,hreg,hsgn,hpm⟩ := hvalid
  let a := t.scale
  let off := t.offset
  let amp := t.amp
  let m := t.blocks
  let ds := t.word
  let marks := t.marks
  let sgn := t.signs
  let codes := code
  let H := hat t γ
  let Mk := t.marker γ
  let B := t.B
  let M := edge a m+γ+1
  have hga : γ < a := by dsimp [a]; linarith
  have ha : 0 < a := lt_trans hg hga
  have hem : 0 ≤ edge a m := by unfold edge; positivity
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hB : 0 ≤ B := by dsimp [B,ScanSpec.B]; positivity
  have hLip : 0 ≤ slopeBudget H := by
    unfold slopeBudget
    apply add_nonneg (abs_nonneg _)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  let tau := tol/(slopeBudget H+1)
  have htau : 0 < tau := by dsimp [tau]; positivity
  let bank := (List.range n).flatMap (fun i => (List.range m).map (fun j => (i,j)))
  have mbank (i j : ℕ) : (i,j) ∈ bank ↔ i < n ∧ j < m := by
    simp [bank,List.mem_flatMap,List.mem_map]
  obtain ⟨radius,hr,_,hb⟩ := FastReadout.bank_ready hα hα1 bank (fun _ => ds)
    (fun x => codes x.1+marks x.2) (fun x => sgn x.1 x.2) (fun _ => a/2)
    M tau hM htau
      (fun x hx => hreg x.1 ((mbank _ _).mp hx).1 x.2 ((mbank _ _).mp hx).2)
      (fun x hx => hsgn x.1 ((mbank _ _).mp hx).1 x.2 ((mbank _ _).mp hx).2)
  obtain ⟨r',hr',hf⟩ := FastReadout.fold_ready hα hα1 ds (a/2) (γ/4) (by positivity)
  let θ := min radius r'/2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθr : θ ≤ radius := by dsimp [θ]; linarith [min_le_left radius r']
  have hθr' : θ ≤ r' := by dsimp [θ]; linarith [min_le_right radius r']
  have hglobal (z : Point) : |(FastReadout.disp α θ (a/2) ds 1 z).2| ≤ a/2+γ/4 := by
    have t := (hf hθ hθr' zero_lt_one z).le
    simpa [abs_of_nonneg (by linarith : 0 ≤ a/2)] using t
  have hH (p : ℝ) : |H.run p| ≤ B := by
    change |((altTeeth a off (a-γ) m).scale (2*amp)).run p| ≤ 2* |amp| *(m:ℝ)
    rw [HingeSum.run_scale,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (abs_altTeeth (sub_pos.mpr hga) a off m p) (by positivity)
  have hoff (q p ε : ℝ) (hz : ∀v:ℝ, |v| ≤ a/2+γ/4 → H.run (p+v)=0) :
      rawPass ⟨t,θ⟩ α γ ε (q,p)=(q,p) := by
    have hshift : H.run (FastReadout.shift α θ (a/2) ds (q+Mk.run p,p)).2=0 := by
      rw [FastReadout.shift_as_delta hα hα1 hθ]
      simp only [Readout.delta,one_mul]
      exact hz _ (hglobal _)
    apply marked_inactive
    simpa only [shearX] using FastReadout.deposition_off hα hα1 hθ (a/2) ε ds H.run (q+Mk.run p,p) hshift
  refine ⟨radius,θ,hr,hθ,?_,?_⟩
  · intro q p ε hp
    apply hoff
    intro v hv
    have hp' : p ≤ γ/2 ∨ edge a m-γ/2 ≤ p := by simpa only [a,m,hP] using hp
    change ((altTeeth a off (a-γ) m).scale (2*amp)).run (p+v)=0
    rw [HingeSum.run_scale,altTeeth_outer_guard m hg hga ho ho' hp' hv,mul_zero]
  intro i hi q p ε hq hp hp' hε hεB
  have hp'' : p ≤ edge a m+γ/2 := by simpa only [a,m,hP] using hp'
  change ε*B ≤ radius/2 at hεB
  rcases block_or_guard m ha hg hp hp'' with ⟨j,hj,hj'⟩ | ⟨j,hj,hlo,hhi⟩
  · have hz (v : ℝ) (hv : |v| ≤ a/2+γ/4) : H.run (p+v)=0 := by
      change ((altTeeth a off (a-γ) m).scale (2*amp)).run (p+v)=0
      rw [HingeSum.run_scale,altTeeth_guard (a:=a) (off:=off) m j hg hga ho ho' hj' hv,mul_zero]
    have hv : |a/2| ≤ a/2+γ/4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hpz : H.run (p-a/2)=0 := by simpa only [sub_eq_add_neg] using hz (-(a/2)) (by simpa using hv)
    have hvz : rawValue t γ i p=0 := by
      unfold rawValue signedValue
      rw [signedAtom_guard m j amp (sgn i) hg hga ho ho' hj',meanCorrection_run]
      change 0 - (-(H.run (p+a/2)+H.run (p-a/2))/2)=0
      rw [hz _ hv,hpz]; ring
    refine ⟨0,by simpa using hoff q p ε hz,by simpa using hB,by simpa [hvz] using htol.le⟩
  have hpmem : |p| ≤ M := abs_le.mpr ⟨by dsimp [M];linarith only [hp,hp'',hg,hem],by dsimp [M];linarith only [hp,hp'',hg,hem]⟩
  have hmark : Mk.run p=marks j := by
    apply marker_on ha.le (by positivity) marks (m-1) j (by omega) p <;> linarith
  obtain ⟨hv,hlocal⟩ := hb (i,j) ((mbank i j).mpr ⟨hi,hj⟩) hθ hθr
  let v := FastReadout.linearDisp α (a/2) ds (codes i+marks j) θ
  change |v.2-sgn i j*(a/2)| < tau at hv
  have h1 : FastReadout.disp α θ (a/2) ds 1 (q+Mk.run p,p)=v := by
    apply hlocal zero_lt_one le_rfl
    · dsimp; rw [hmark,show q+marks j-(codes i+marks j)=q-codes i by ring]; linarith
    · exact hpmem
  have h2 : FastReadout.disp α θ (a/2) ds 1 (q+Mk.run p+ε*H.run (p+v.2),p)=v := by
    apply hlocal zero_lt_one le_rfl
    · dsimp
      rw [hmark,show q+marks j+ε*H.run (p+v.2)-(codes i+marks j)=(q-codes i)+ε*H.run (p+v.2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hε]
      have hx := mul_le_mul_of_nonneg_left (hH (p+v.2)) hε
      linarith
    · exact hpmem
  let u := H.run (p+v.2)
  have hd := FastReadout.deposition_on hα hα1 hθ (a/2) ε ds H.run (q+Mk.run p,p) v h1 h2
  have heq : rawPass ⟨t,θ⟩ α γ ε (q,p)=(q+ε*u,p) := by
    apply marked_active
    simpa only [shearX,bumpX] using hd
  refine ⟨u,heq,hH _,?_⟩
  have err := readPass_error H p (a/2) (sgn i j) v.2 (hpm i hi j hj)
  have hdiff : (sgn i j/2)*(H.run (p+a/2)-H.run (p-a/2)) = signedValue t γ i p := by
    unfold signedValue
    rw [signedAtom_on m j amp (sgn i) hj hg hga ho ho' (by linarith) (by linarith)]
    have h1' : |a/2| ≤ a/2+γ/4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h2' : |-(a/2)| ≤ a/2+γ/4 := by simpa using h1'
    change (sgn i j/2)*(((altTeeth a off (a-γ) m).scale (2*amp)).run (p+a/2)-
      ((altTeeth a off (a-γ) m).scale (2*amp)).run (p-a/2))=_
    simp only [HingeSum.run_scale]
    rw [altTeeth_on_block m j hj hg hga ho ho' (by linarith) (by linarith) h1',
      show p-a/2=p+ -(a/2) by ring,
      altTeeth_on_block m j hj hg hga ho ho' (by linarith) (by linarith) h2']
    ring
  rw [hdiff] at err
  have he : u-rawValue t γ i p =
      H.run (p+v.2)-(H.run (p+a/2)+H.run (p-a/2))/2-signedValue t γ i p := by
    unfold rawValue
    rw [meanCorrection_run]
    dsimp only [u,H,a]
    ring
  rw [he]
  refine err.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hv.le hLip
  have ht : slopeBudget H*tau ≤ tol := by
    dsimp [tau]
    field_simp [show slopeBudget H+1≠0 by positivity]
    nlinarith
  exact hmul.trans ht

end CW2.Grouped
