import CW4.Registers
import CW4.Periodic
import CW4.Upper

/-! The two good fractional carriers need six reversible updates and a final
    shift. This file compiles the actual fixed-width decoder; its support
    invariant quantifies over every value of the two dirty registers. -/
noncomputable section
namespace CW4.Upper
open Set

private structure DProg {m : ℕ} (α : ℝ) (D : ℕ) (S : Set (Fin m))
    (R X : State m) : Prop where
  tracks : Tracks α m D seg R X
  cont : ContinuousOn X seg
  keep : ∀ t, ∀ j∈S, X t j=R t j

private theorem DProg.start {m} (α : ℝ) (S : Set (Fin m)) (X : State m)
    (hX : ContinuousOn X seg) : DProg α 0 S X X := by
  refine ⟨?_,hX,fun _ _ _ => rfl⟩
  exact Tracks.affine X (AffineMap.id ℝ (V m))

private theorem DProg.append {m D e} {α} {S : Set (Fin m)} {R X : State m}
    {G : ℝ→ℝ} (p : DProg α D S R X) (hG : Addable α e S R G) (tar : Fin m)
    (hT : tar∉S) (b : ℝ) :
    DProg α (D+e) S R (plus X tar (fun t => b*G t)) := by
  refine ⟨tracks_chain p.tracks p.cont (hG.run tar hT b _ p.cont p.keep),
    continuousOn_plus p.cont _ (continuousOn_const.mul hG.cont),?_⟩
  intro t j hj
  simpa [plus, ne_of_mem_of_not_mem hj hT] using p.keep t j hj

private theorem DProg.unary {m D e} {α} (hα : 0<α) (hα' : α<1)
    {S : Set (Fin m)} {R X : State m} {G : ℝ→ℝ}
    (p : DProg α D S R X) (hG : GlobalApprox α 2 e (planeShear G))
    (src tar : Fin m) (hst : src≠tar) (hT : tar∉S) (b : ℝ) :
    DProg α (D+e) S R (plus X tar (fun t => b*G (X t src))) := by
  refine ⟨tracks_chain p.tracks p.cont (track_unary hα hα' src tar hst p.cont
     (fun _ _ => mem_univ _) (unary_global hG) b),
    continuousOn_plus p.cont _ (continuousOn_const.mul ((cont_of_shear hG).comp_continuousOn
      ((continuous_apply src).comp_continuousOn p.cont))),?_⟩
  intro t j hj
  simpa [plus, ne_of_mem_of_not_mem hj hT] using p.keep t j hj

/-- Compile the decoder from reversible additions of low/high bounds.
    Exact output is an identity of whole traces, without good-carrier
    assumptions; the two-good lemma is used only after compilation. -/
private theorem decodeNet_aux {m d e} {α : ℝ} (hα : 0<α) (hα' : α<1)
    (X : State m) (hX : ContinuousOn X seg) (i j k y : Fin m)
    (hij : i≠j) (hik : i≠k) (hiy : i≠y) (hyj : y≠j) (hyk : y≠k)
    (b : ℝ) (Gd Gφ : ℝ→ℝ) (hφ : GlobalApprox α 2 e (planeShear Gφ))
    (hl : Addable α d {j,k} X (fun t => min (Gd (X t j)) (Gd (X t k))))
    (hu : Addable α d {j,k} X (fun t => max (Gd (X t j)) (Gd (X t k)))) :
    Tracks α m (5*d+2*e) seg X
      (plus X y (fun t => b*decode Gd Gφ (X t i) (X t j) (X t k))) := by
  let S : Set (Fin m) := {j,k}
  have hi : i∉S := by simp [S,hij,hik]
  have hy : y∉S := by simp [S,hyj,hyk]
  let p₀ := DProg.start α S X hX
  let p₁ := p₀.append hl i hi (-1)
  let p₂ := p₁.unary hα hα' hφ i y hiy hy b
  let p₃ := p₂.append hl i hi 1
  let p₄ := p₃.append hu i hi (-1)
  let p₅ := p₄.unary hα hα' hφ i y hiy hy (-b)
  let p₆ := p₅.append hu i hi 1
  let p₇ := p₆.append hl y hy b
  apply (p₇.tracks.mono_depth (show _ ≤ 5*d+2*e by omega)).congr (fun _ _ => rfl)
  intro t ht; funext l
  by_cases hly : l=y
  · subst l
    simp [plus,decode,hiy,Ne.symm hiy,sub_eq_add_neg]
    ring
  · by_cases hli : l=i
    · subst l; simp [plus,hiy]
    · simp [plus,hli,hly]

/-- Full, compiled, four-register decoder; the finite-budget profiles are
    arbitrary global extensions. Their desired values on the encoded strip
    are used later, independently of the implementation. -/
theorem decodeNet {m d e : ℕ} {α : ℝ} (hα : 0<α) (hα' : α<1)
    (X : State m) (hX : ContinuousOn X seg) (i j k y : Fin m)
    (hij : i≠j) (hik : i≠k) (hiy : i≠y) (hyj : y≠j) (hyk : y≠k)
    (b : ℝ) (Gd Gφ : ℝ→ℝ) (hd : GlobalApprox α 2 d (planeShear Gd))
    (hφ : GlobalApprox α 2 e (planeShear Gφ)) :
    Tracks α m (40*(d+e+2)) seg X
      (plus X y (fun t => b*decode Gd Gφ (X t i) (X t j) (X t k))) := by
  let S : Set (Fin m) := {j,k}
  have hi : i∉S := by simp [S,hij,hik]
  have hy : y∉S := by simp [S,hyj,hyk]
  have spare (z : Fin m) (_ : z∉S) : ∃ w∉S, w≠z := by
    by_cases h : z=i
    · exact ⟨y,hy,h ▸ hiy.symm⟩
    · exact ⟨i,hi,Ne.symm h⟩
  have read (w : Fin m) (hw : w∈S) :
      Addable α d S X (fun t=>Gd (X t w)) :=
    addable_unary hα hα' w hw ((continuous_apply w).comp_continuousOn hX)
      (fun _ _=>mem_univ _) (unary_global hd)
  have J := read j (by simp [S])
  have K := read k (by simp [S])
  have hrelu : GlobalApprox α 2 2 (planeShear (fun x => max x 0)) := by
    simpa using hingeShear_global α 0 1 hα hα'
  have hp := (K.sub J).borrow hα hα' hrelu spare
  have hl := K.sub hp
  have hu := J.add hp
  have eqL (t : ℝ) : Gd (X t k)-max (Gd (X t k)-Gd (X t j)) 0
      = min (Gd (X t j)) (Gd (X t k)) := by
    rcases le_total (Gd (X t j)) (Gd (X t k)) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),min_eq_left h]; ring
    · rw [max_eq_right (sub_nonpos.mpr h),min_eq_right h]; ring
  have eqU (t : ℝ) : Gd (X t j)+max (Gd (X t k)-Gd (X t j)) 0
      = max (Gd (X t j)) (Gd (X t k)) := by
    rcases le_total (Gd (X t j)) (Gd (X t k)) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right h]; ring
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left h]; ring
  simp only [eqL] at hl
  simp only [eqU] at hu
  apply (decodeNet_aux hα hα' X hX i j k y hij hik hiy hyj hyk b Gd Gφ hφ hl hu).mono_depth
  omega

/-- Restricting both approximable extensions back to the intended periodic
    profiles only needs half a unit of buffer on the active carrier. -/
theorem decode_eq_on_strip {G H d φ : ℝ→ℝ} {U a b c : ℝ}
    (hG : ∀ x, |x|≤U → G x = d x) (hH : ∀ x, |x|≤U → H x = φ x)
    (hd : ∀ x, 0≤d x ∧ d x≤1/2) (ha : |a|+1/2≤U) (hb : |b|≤U) (hc : |c|≤U) :
    decode G H a b c = decode d φ a b c := by
  have hbuffer (v : ℝ) (hv : 0≤v) (hv' : v≤1/2) : |a-v|≤U := by
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hv]; linarith)
  have hl := hbuffer (min (d b) (d c)) (le_min (hd b).1 (hd c).1)
      ((min_le_left _ _).trans (hd b).2)
  have hu := hbuffer (max (d b) (d c)) ((hd b).1.trans (le_max_left _ _))
      (max_le (hd b).2 (hd c).2)
  simp only [decode,hG b hb,hG c hc,hH _ hl,hH _ hu]

end CW4.Upper
