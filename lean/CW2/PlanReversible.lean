import CW2.BendStability

noncomputable section
namespace CW2

/-- Explicit adjugate affine inverse. It introduces no nonlinear operation
or extra network layer. Nonsingularity is a proved premise of all uses. -/
def Affine.inverse (A : Affine) : Affine :=
  ⟨A.d/A.det,-A.b/A.det,-A.c/A.det,A.a/A.det,
    (A.b*A.v-A.d*A.u)/A.det,(A.c*A.u-A.a*A.v)/A.det⟩

theorem Affine.inverse_left (A : Affine) (hA : A.det≠0) (z : Point) : A.inverse.run (A.run z)=z := by
  apply Prod.ext <;> simp only [Affine.inverse,Affine.run,Prod.fst,Prod.snd]
  all_goals
    generalize e : A.det = d
    have hd : d≠0 := by rw [←e]; exact hA
    field_simp [hd]
    rw [←e]
    unfold Affine.det
    ring

theorem Affine.inverse_right (A : Affine) (hA : A.det≠0) (z : Point) : A.run (A.inverse.run z)=z := by
  apply Prod.ext <;> simp only [Affine.inverse,Affine.run,Prod.fst,Prod.snd]
  all_goals
    generalize e : A.det = d
    have hd : d≠0 := by rw [←e]; exact hA
    field_simp [hd]
    rw [←e]
    unfold Affine.det
    ring

def Reversible.ofAffine (α : ℝ) (A : Affine) (hA : A.det≠0) : Reversible α :=
  ⟨A.run,A.inverse.run,0,A.continuous_run,A.inverse.continuous_run,A.inverse_left hA,A.inverse_right hA,
    compiles_affine α A,compiles_affine α A.inverse⟩

namespace Matched
open CW2.Stability

def invBends (α : ℝ) : List Bend→Point→Point
  | [] => id
  | b::bs => b.inv α ∘ invBends α bs

def planInv (α : ℝ) (A : Affine) (bs : List Bend) : Point→Point := A.inverse.run ∘ invBends α bs

/-- A reversible program is built by composing the actual one-layer corners. -/
def reversibleBends {α : ℝ} (ha : 0 < α) (hb : α < 1) (bs : List Bend)
    (hdet : ∀ b∈bs,det2 b.vin b.vout≠0) : Reversible α := by
  induction bs with
  | nil => exact Reversible.ofAffine α Affine.ident (by norm_num [Affine.ident,Affine.det])
  | cons b bs ih =>
    exact (ih (fun c hc => hdet c (List.mem_cons_of_mem _ hc))).after
      (Reversible.bend ha hb b.center (hdet b List.mem_cons_self))

theorem reversibleBends_F {α : ℝ} (ha : 0 < α) (hb : α < 1) (bs : List Bend)
    (hdet : ∀ b∈bs,det2 b.vin b.vout≠0) :
    (reversibleBends ha hb bs hdet).F=runBends α bs := by
  induction bs with
  | nil => funext z; simp [reversibleBends,Reversible.ofAffine,runBends]
  | cons b bs ih =>
    change (reversibleBends ha hb bs (fun c hc => hdet c (List.mem_cons_of_mem _ hc))).F ∘ b.run α = _
    rw [ih] <;> rfl

theorem reversibleBends_I {α : ℝ} (ha : 0 < α) (hb : α < 1) (bs : List Bend)
    (hdet : ∀ b∈bs,det2 b.vin b.vout≠0) :
    (reversibleBends ha hb bs hdet).I=invBends α bs := by
  induction bs with
  | nil =>
    funext z; simp [reversibleBends,Reversible.ofAffine,invBends,Affine.inverse,Affine.ident,Affine.det,Affine.run]
  | cons b bs ih =>
    change b.inv α ∘ (reversibleBends ha hb bs (fun c hc => hdet c (List.mem_cons_of_mem _ hc))).I = _
    rw [ih] <;> rfl

theorem reversibleBends_cost {α : ℝ} (ha : 0 < α) (hb : α < 1) (bs : List Bend)
    (hdet : ∀ b∈bs,det2 b.vin b.vout≠0) : (reversibleBends ha hb bs hdet).cost=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change 1+(reversibleBends ha hb bs (fun c hc => hdet c (List.mem_cons_of_mem _ hc))).cost=bs.length+1
    rw [ih]
    omega

def planReversible {α : ℝ} (ha : 0 < α) (hb : α < 1) (A : Affine) (bs : List Bend)
    (hA : A.det≠0) (hdet : ∀ b∈bs,det2 b.vin b.vout≠0) : Reversible α :=
  (reversibleBends ha hb bs hdet).after (Reversible.ofAffine α A hA)

theorem planReversible_F {α : ℝ} (ha : 0 < α) (hb : α < 1) (A : Affine) (bs : List Bend)
    (hA : A.det≠0) (hdet : ∀ b∈bs,det2 b.vin b.vout≠0) :
    (planReversible ha hb A bs hA hdet).F=planEval α A bs := by
  simp [planReversible,Reversible.after,Reversible.ofAffine,planEval,reversibleBends_F]

theorem planReversible_I {α : ℝ} (ha : 0 < α) (hb : α < 1) (A : Affine) (bs : List Bend)
    (hA : A.det≠0) (hdet : ∀ b∈bs,det2 b.vin b.vout≠0) :
    (planReversible ha hb A bs hA hdet).I=planInv α A bs := by
  simp [planReversible,Reversible.after,Reversible.ofAffine,planInv,reversibleBends_I]

theorem planReversible_cost {α : ℝ} (ha : 0 < α) (hb : α < 1) (A : Affine) (bs : List Bend)
    (hA : A.det≠0) (hdet : ∀ b∈bs,det2 b.vin b.vout≠0) :
    (planReversible ha hb A bs hA hdet).cost=bs.length := by
  simp [planReversible,Reversible.after,Reversible.ofAffine,reversibleBends_cost]

theorem planInv_left {α : ℝ} (ha : 0 < α) (hb : α < 1) (A : Affine) (bs : List Bend)
    (hA : A.det≠0) (hdet : ∀ b∈bs,det2 b.vin b.vout≠0) :
    Function.LeftInverse (planInv α A bs) (planEval α A bs) := by
  let R := planReversible ha hb A bs hA hdet
  have hF := planReversible_F ha hb A bs hA hdet
  have hI := planReversible_I ha hb A bs hA hdet
  intro z
  have hh := R.left z
  rw [show R.F=planEval α A bs from hF, show R.I=planInv α A bs from hI] at hh
  exact hh

theorem affineInverse_cont {A : ℝ→Affine} (hc : LinearContinuousAt0 A) (hdet : (A 0).det≠0) :
    LinearContinuousAt0 (fun t => (A t).inverse) := by
  rcases hc with ⟨ha,hb,hc,hd⟩
  have he : (A 0).a*(A 0).d-(A 0).b*(A 0).c≠0 := hdet
  unfold LinearContinuousAt0 Affine.inverse Affine.det
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> fun_prop (discharger := exact he)

theorem affineInverse_uniform_lip (A : ℝ→Affine) (hc : LinearContinuousAt0 A)
    (hdet : (A 0).det≠0) : ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ ε, |ε| < r → ∀ x y,
      dist ((A ε).inverse.run x) ((A ε).inverse.run y) ≤ L*dist x y := by
  obtain ⟨r,hr,hh⟩ := matrixDiff_radius (affineInverse_cont hc hdet) zero_lt_one
  let L := matrixBudget (A 0).inverse+1
  refine ⟨r,L,hr,by dsimp [L]; linarith [matrixBudget_nonneg (A 0).inverse],?_⟩
  intro ε hε x y
  have h := hh ε hε
  have hb : matrixBudget (A ε).inverse ≤ L :=
    (matrixBudget_triangle (A ε).inverse (A 0).inverse).trans (add_le_add_left h _)
  exact (affine_dist_le (A ε).inverse x y).trans (mul_le_mul_of_nonneg_right hb dist_nonneg)

theorem word_invBends (α ε : ℝ) (fs : List (ℝ→Bend)) :
    word (fs.map fun f t => (f t).inv α) ε = invBends α (fs.map fun f => f ε) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [word,invBends,ih]

/-- One uniform global inverse Lipschitz constant for the entire matched
plan. Each determinant condition is explicit; no compact inverse theorem
is substituted at the activation cuts. -/
theorem planInv_uniform_lip {α : ℝ} (ha : 0 < α) (hb : α < 1) (A : ℝ→Affine)
    (fs : List (ℝ→Bend)) (hAc : LinearContinuousAt0 A) (hA : (A 0).det≠0)
    (hvin : ∀ f∈fs,ContinuousAt (fun t => (f t).vin) 0)
    (hvout : ∀ f∈fs,ContinuousAt (fun t => (f t).vout) 0)
    (hdet : ∀ f∈fs,det2 (f 0).vin (f 0).vout≠0) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ ε, |ε| < r → ∀ x y,
      dist (planInv α (A ε) (fs.map fun f => f ε) x)
        (planInv α (A ε) (fs.map fun f => f ε) y) ≤ L*dist x y := by
  obtain ⟨r,L,hr,hL,hI⟩ := affineInverse_uniform_lip A hAc hA
  have hword : ∀ f∈(fs.map fun f t => (f t).inv α), ∃ r L : ℝ,
      0 < r ∧ 0 < L ∧ ∀ ε, |ε| < r → ∀ x y,dist (f ε x) (f ε y) ≤ L*dist x y := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact cornerInv_uniform_lip ha hb (fun t => (g t).center) (fun t => (g t).vin) (fun t => (g t).vout)
      (hvin g hg) (hvout g hg) (hdet g hg)
  obtain ⟨s,M,hs,hM,hD⟩ := word_uniform_lip (fs.map fun f t => (f t).inv α) hword
  refine ⟨min r s,L*M,lt_min hr hs,mul_pos hL hM,?_⟩
  intro ε hε x y
  have hI' := hI ε (hε.trans_le (min_le_left _ _)) (invBends α (fs.map fun f => f ε) x)
    (invBends α (fs.map fun f => f ε) y)
  have hD' := hD ε (hε.trans_le (min_le_right _ _)) x y
  rw [word_invBends] at hD'
  exact hI'.trans ((mul_le_mul_of_nonneg_left hD' hL.le).trans (le_of_eq (by ring)))

end Matched
end CW2
