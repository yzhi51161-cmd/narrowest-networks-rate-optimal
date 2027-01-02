import CW4.Hinge
import CW4.FastFold
import CW4.Composition

/-! Logarithmic depth periodic readout by a single fold followed by compact
closure and induction. No assertion about an actual network on an unbounded
strip is needed. -/
noncomputable section
namespace CW4
open Set

theorem hingeShear_global (α τ c : ℝ) (ha0 : 0<α) (ha1 : α<1) :
    GlobalApprox α 2 2 (planeShear (fun x => c*max (x-τ) 0)) := by
  refine ⟨continuous_planeShear _ (by fun_prop),fun K hK ε hε => ?_⟩
  obtain ⟨n,hw,he⟩ := hinge_exact α τ c ha0 ha1 K hK
  refine ⟨n,?_,?_,fun x hx j => ?_⟩
  · simp [ExactWidth,hw]
  · simp [Net.depth,hw]
  · simpa [he x hx] using hε

private theorem ga_aff {α : ℝ} {i o w : ℕ} (A : Aff i o) : GlobalApprox α w 0 A :=
  ⟨A.continuous_of_finiteDimensional,fun _ _ => ApproxOn.affine A⟩

theorem sand2 {α : ℝ} {D : ℕ} {F : V 2 → V 2} (hF : GlobalApprox α 2 D F)
    (A B : Aff 2 2) : GlobalApprox α 2 D (B ∘ F ∘ A) := by
  simpa [Function.comp_assoc] using ((ga_aff A).comp hF).comp (ga_aff B)

private theorem eq2 {u v : V 2} (h0 : u 0=v 0) (h1 : u 1=v 1) : u=v := by
  funext i; fin_cases i
  · exact h0
  · exact h1

def swap2 := aff2 0 1 0 1 0 0

def foldMap (θ : ℝ) (z : V 2) := vec2 (tent (z 0)-θ*z 1) (z 0)
def unfoldMap (θ : ℝ) (z : V 2) := vec2 (z 1) ((tent (z 1)-z 0)/θ)

theorem tent_expand (x : ℝ) : tent x=2*x-4*max (x-1/2) 0 := by
  unfold tent; split_ifs with h
  · rw [max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]; ring

private theorem ga_fold (α θ : ℝ) (ha0 : 0<α) (ha1 : α<1) :
    GlobalApprox α 2 2 (foldMap θ) := by
  have h := sand2 (hingeShear_global α (1/2) (-4) ha0 ha1)
      (aff2 1 0 0 2 (-θ) 0) swap2
  convert h using 1
  funext x; apply eq2 <;> simp [Function.comp_apply,foldMap,swap2,tent_expand] <;> ring

private theorem ga_unfold (α θ : ℝ) (hθ : θ ≠ 0) (ha0 : 0<α) (ha1 : α<1) :
    GlobalApprox α 2 2 (unfoldMap θ) := by
  have h := sand2 (hingeShear_global α (1/2) 4 ha0 ha1)
      swap2 (aff2 1 0 0 (2/θ) (-1/θ) 0)
  convert h using 1
  funext x; apply eq2 <;> simp [Function.comp_apply,unfoldMap,swap2,tent_expand] <;>
    ring

private theorem ga_scale {α : ℝ} {D : ℕ} {g : ℝ → ℝ}
    (h : GlobalApprox α 2 D (planeShear g)) (c : ℝ) (hc : c ≠ 0) :
    GlobalApprox α 2 D (planeShear (fun x => c*g x)) := by
  have hh := sand2 h (aff2 1 0 0 0 (1/c) 0) (aff2 1 0 0 0 c 0)
  convert hh using 1
  funext x; apply eq2 <;> simp [Function.comp_apply] <;> field_simp <;> ring

private theorem ga_replay {α θ : ℝ} {D : ℕ} {g : ℝ → ℝ}
    (ha0 : 0<α) (ha1 : α<1) (hθ : 0<θ) (h : GlobalApprox α 2 D (planeShear g)) :
    GlobalApprox α 2 (D+2) (FastFold.replay α θ g) := by
  have hh := ((FastFold.ga_fold α θ).comp (ga_scale h
    (θ*CW2.FastReadout.ξ α) (mul_ne_zero hθ.ne' (CW2.FastReadout.xi_pos ha0).ne'))).comp
      (FastFold.ga_unfold ha0 ha1 θ hθ.ne')
  rw [show 1+D+1=D+2 by omega] at hh
  simpa only [FastFold.replay,Function.comp_apply] using hh

theorem ga_orient {α : ℝ} {D : ℕ} {g : ℝ → ℝ} {K M : ℝ}
    (ha0 : 0<α) (ha1 : α<1) (h : GlobalApprox α 2 D (planeShear g))
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hm : ∀ t, |g t| ≤ M)
    (hl : ∀ x y, |g x-g y| ≤ K*|x-y|) (h1 : g 1=0) :
    GlobalApprox α 2 (D+2) (planeShear (orient g)) := by
  have hLf : LipschitzWith ⟨2*K,by positivity⟩ (orient g) :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      simpa only [Real.dist_eq] using orient_lip hK hl h1 x y)
  refine ⟨continuous_planeShear _ hLf.continuous,fun S hS => ApproxOn.limit ?_⟩
  intro ε hε
  obtain ⟨b,hb⟩ := hS.bddAbove_image (f := fun z : V 2 => |z 1|) (by fun_prop)
  let B := max 0 b
  have hB : 0 ≤ B := le_max_left _ _
  let H := 1 + M + K*(6*B+4*M)
  have hH : 0 < H := by dsimp [H]; positivity
  let θ := ε / (2*H)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hs : θ*H < ε := by dsimp [θ]; field_simp; linarith
  refine ⟨_,(ga_replay ha0 ha1 hθ h).2 S hS, ?_⟩
  intro x hx i
  have hy : |x 1| ≤ B := (hb ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  obtain ⟨he₁,he₂⟩ := FastFold.replay_bound (x := x 0) g ha0 ha1 hθ hK hM hB hm hl h1 hy
  have hl₁ : M ≤ H := by dsimp [H]; nlinarith [mul_nonneg hK (show 0≤6*B+4*M by positivity)]
  have hl₂ : K*(6*B+4*M) ≤ H := by dsimp [H]; linarith
  have he : vec2 (x 0) (x 1)=x := by funext j; fin_cases j <;> rfl
  rw [he] at he₁ he₂
  fin_cases i
  · change |FastFold.replay α θ g x 0-x 0| < ε
    exact he₁.trans_lt ((mul_le_mul_of_nonneg_left hl₁ hθ.le).trans_lt hs)
  · change |FastFold.replay α θ g x 1-(x 1+orient g (x 0))| < ε
    exact he₂.trans_lt ((by nlinarith only [mul_le_mul_of_nonneg_left hl₂ hθ.le] : K*θ*(6*B+4*M)≤θ*H).trans_lt hs)

/-- Fixed depth per fold, independent of slope bounds, compact set, and tolerance. -/
theorem ga_foldN {α : ℝ} {D : ℕ} {g : ℝ → ℝ} {K M : ℝ}
    (ha0 : 0<α) (ha1 : α<1) (h : GlobalApprox α 2 D (planeShear g))
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hm : ∀ t, |g t| ≤ M)
    (hl : ∀ x y, |g x-g y| ≤ K*|x-y|) (h0 : g 0=0) (h1 : g 1=0) (n : ℕ) :
    GlobalApprox α 2 (D+2*n) (planeShear (foldN g n)) := by
  suffices ∀ n : ℕ, GlobalApprox α 2 (D+2*n) (planeShear (foldN g n)) ∧
        (∃ k ≥ (0:ℝ), ∀ x y, |foldN g n x-foldN g n y| ≤ k*|x-y|) ∧
        (∀ x, |foldN g n x| ≤ M) ∧ foldN g n 0=0 ∧ foldN g n 1=0 from (this n).1
  intro j; induction j with
  | zero => simpa [foldN] using And.intro h ⟨⟨K,hK,hl⟩,hm,h0,h1⟩
  | succ j ih =>
    obtain ⟨hG,⟨k,hk,hL⟩,hb,he0,he1⟩ := ih
    refine ⟨?_,⟨2*k,by positivity,orient_lip hk hL he1⟩,orient_bound hb,orient_ends he0⟩
    simpa only [foldN, Nat.mul_succ, Nat.add_assoc] using ga_orient ha0 ha1 hG hk hM hb hL he1

/-- A piecewise-affine, compactly supported seed with three hinges.
On [0,a] it is b(1−a)u; on [a,1] it is ba(1−u). -/
def tentSeed (a b u : ℝ) : ℝ :=
  b*((1-a)*max u 0 - max (u-a) 0 + a*max (u-1) 0)

theorem tentSeed_ga (α a b : ℝ) (h0 : 0<α) (h1 : α<1) :
    GlobalApprox α 2 6 (planeShear (tentSeed a b)) := by
  have h := ((hingeShear_global α 0 (b*(1-a)) h0 h1).comp
       (hingeShear_global α a (-b) h0 h1)).comp
       (hingeShear_global α 1 (b*a) h0 h1)
  convert h using 1
  funext x; apply eq2 <;> simp [Function.comp_apply, tentSeed] <;> ring

theorem tentSeed_zero_left {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {u : ℝ} (hu : u ≤ 0) :
    tentSeed a b u = 0 := by
  simp [tentSeed,max_eq_right hu,max_eq_right (by linarith : u-a≤0),
    max_eq_right (by linarith : u-1≤0)]

theorem tentSeed_zero_right {a : ℝ} (ha : a ≤ 1) (b : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    tentSeed a b u = 0 := by
  rw [tentSeed,max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
  ring

private theorem max_lip (x y t : ℝ) : |max (x-t) 0-max (y-t) 0| ≤ |x-y| := by
  rcases le_total (x-t) 0 with h₁ | h₁ <;> rcases le_total (y-t) 0 with h₂ | h₂ <;>
    simp only [max_eq_right h₁,max_eq_left h₁,max_eq_right h₂,max_eq_left h₂] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]

theorem tentSeed_bounds {a : ℝ} (ha : 0<a) (ha' : a<1) (b : ℝ) :
    (∃ M≥(0:ℝ),∀ t, |tentSeed a b t| ≤ M) ∧
    (∃ k≥(0:ℝ),∀ x y, |tentSeed a b x - tentSeed a b y| ≤ k*|x-y|) := by
  constructor
  · obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
        (f := fun t => |tentSeed a b t|) (by unfold tentSeed; fun_prop)
    refine ⟨max 0 B,le_max_left _ _,fun t => ?_⟩
    by_cases ht : t ≤ 0
    · rw [tentSeed_zero_left ha.le _ ht,abs_zero]; exact le_max_left _ _
    by_cases ht' : 1 ≤ t
    · rw [tentSeed_zero_right ha'.le _ ht',abs_zero]; exact le_max_left _ _
    exact (hB ⟨t,⟨(lt_of_not_ge ht).le,(lt_of_not_ge ht').le⟩,rfl⟩).trans (le_max_right _ _)
  · refine ⟨2*|b|,by positivity,fun x y => ?_⟩
    let X := max x 0 - max y 0
    let Y := max (x-a) 0 - max (y-a) 0
    let Z := max (x-1) 0 - max (y-1) 0
    have hx : |X| ≤ |x-y| := by simpa [X] using max_lip x y 0
    have hy : |Y| ≤ |x-y| := max_lip x y a
    have hz : |Z| ≤ |x-y| := max_lip x y 1
    rw [show tentSeed a b x-tentSeed a b y=b*((1-a)*X-Y+a*Z) by
      unfold tentSeed X Y Z; ring,abs_mul]
    calc
      _ ≤ |b| * ((1-a)*|X|+|Y|+a*|Z|) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have h₁ := abs_add_le ((1-a)*X-Y) (a*Z)
        have h₂ := abs_sub ((1-a)*X) Y
        rw [abs_mul,abs_of_nonneg ha.le] at h₁
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ha'.le)] at h₂
        linarith
      _ ≤ |b| * ((1-a)*|x-y|+|x-y|+a*|x-y|) := by
        gcongr <;> linarith
      _ = _ := by ring

/-- The network agrees, in the fixed-depth compact closure, with the
desired shear throughout the strip; its continuation outside is harmless.
The bound is on a GLOBAL approximable extension, making later
composition possible without extrapolating the scalar premise. -/
theorem oddBlock_ext (α a b : ℝ) {p:ℝ→ℝ} (ha0:0<α) (ha1:α<1)
    (ha:0<a) (ha':a<1) (hper:∀ z:ℝ,∀ k:ℕ,p (z+k)=p z)
    (hodd:∀ z:ℝ,p (-z) = -p z)
    (hseed:∀ u∈Set.Icc (0:ℝ) 1, p (u/2)=tentSeed a b u)
    (n:ℕ) (hn:2≤n) :
    ∃ G : ℝ → ℝ, GlobalApprox α 2 (6+2*n) (planeShear G) ∧
      ∀ x, |x| ≤ (2:ℝ)^(n-2) → G x = p x := by
  obtain ⟨⟨M,hM,hm⟩,⟨K,hK,hL⟩⟩ := tentSeed_bounds ha ha' b
  have hf := ga_foldN ha0 ha1 (tentSeed_ga α a b ha0 ha1) hK hM hm hL
       (tentSeed_zero_left ha.le b le_rfl) (tentSeed_zero_right ha'.le b le_rfl) n
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  let v : ℝ := (2:ℝ)^j
  have hv : 0 < v := by dsimp [v]; positivity
  let S := fun x : ℝ => (x+v)/(2*v)
  refine ⟨fun x => foldN (tentSeed a b) (j+2) (S x), ?_, ?_⟩
  · have hh := sand2 hf (aff2 (1/(2*v)) 0 (1/2) 0 1 0) (aff2 (2*v) 0 (-v) 0 1 0)
    convert hh using 1
    funext x; apply eq2 <;> simp [Function.comp_apply,S] <;> field_simp <;> ring
  · intro x hx
    have hx' : |x| ≤ v := by simpa [v] using hx
    have hu : S x ∈ Set.Icc (0:ℝ) 1 := by
      rcases abs_le.mp hx' with ⟨hlo,hhi⟩
      constructor
      · dsimp [S]; apply div_nonneg <;> linarith
      · dsimp [S]; rw [div_le_iff₀ (by positivity)]; linarith
    change foldN (tentSeed a b) (j+2) (S x) = p x
    rw [foldN_wave _ p (fun u hu => (hseed u hu).symm) hper hodd (j+2) _ hu]
    have hp := hper x (2^j)
    push_cast at hp
    convert hp using 2
    dsimp [S,v]; rw [pow_add]; norm_num; field_simp; ring

theorem oddBlock_strip (α a b : ℝ) {p:ℝ→ℝ} (ha0:0<α) (ha1:α<1)
    (ha:0<a) (ha':a<1) (hper:∀ z:ℝ,∀ k:ℕ,p (z+k)=p z)
    (hodd:∀ z:ℝ,p (-z) = -p z)
    (hseed:∀ u∈Set.Icc (0:ℝ) 1, p (u/2)=tentSeed a b u)
    (n:ℕ) (hn:2≤n) (S:Set (V 2)) (hS:IsCompact S)
    (hstrip:∀ z∈S, |z 0|≤(2:ℝ)^(n-2)) :
    ApproxOn α 2 (6+2*n) S (planeShear p) := by
  obtain ⟨G,hG,h⟩ := oddBlock_ext α a b ha0 ha1 ha ha' hper hodd hseed n hn
  intro ε hε
  obtain ⟨net,hwidth,hdepth,he⟩ := hG.2 S hS ε hε
  refine ⟨net,hwidth,hdepth,fun x hx j => ?_⟩
  simpa only [planeShear,h (x 0) (hstrip x hx)] using he x hx j

end CW4
