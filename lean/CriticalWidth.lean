import Merge
import CW2.Public
import CWL.RateLower
import CW3.Main
import CW4.Two

open CW4
namespace CriticalWidth

theorem premise : CommonSplinePremiseAt 105200000 :=
  Merge.premiseAt (fun _ hf L hL => CW2.theorem_two hf L hL)

theorem planar (α : ℝ) (ha : 0 < α) (hb : α < 1) : ScalarP 105200000 α := by
  intro f hf L hL
  obtain ⟨p,hp,he,hn⟩ := premise f hf L hL
  exact ⟨p,hp,he,hn α ha hb⟩

noncomputable def inl : Aff 1 2 := (LinearMap.pi ![LinearMap.proj 0, 0]).toAffineMap
noncomputable def snd : Aff 2 1 := (LinearMap.pi fun _ => LinearMap.proj 1).toAffineMap

theorem upper_one (α : ℝ) (ha : 0 < α) (hb : α < 1) (f : Fin 1 → ℝ → ℝ) (hf : ∀ j, UnitC2 (f j))
    (L : ℕ) (hL : 1 ≤ L) : ∃ n : Net α 1 1, ExactWidth 2 n ∧ n.depth ≤ L ∧
      ∀ t ∈ seg, ∀ j, |n.eval (vec1 t) j - f j t| ≤ 106000000/(L:ℝ)^4 := by
  obtain ⟨p,_,he,hn⟩ := planar α ha hb (f 0) (hf 0) L hL
  have hL' : (0:ℝ) < (L:ℝ)^4 := by positivity
  have hc : Continuous fun t : ℝ => vec2 t 0 := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  obtain ⟨N,hw,hd,hN⟩ := hn ((fun t => vec2 t 0) '' seg) (isCompact_Icc.image hc)
    (by rintro _ ⟨t,ht,rfl⟩; exact ht) (800000/(L:ℝ)^4) (by positivity)
  refine ⟨(N.pre inl).thenNet (.out snd), ?_, ?_, ?_⟩
  · intro d hdm; apply hw; simpa [Net.widths] using hdm
  · simpa [Net.depth, Net.widths] using hd
  · intro t ht j
    have e1 : inl (vec1 t) = vec2 t 0 := by
      ext i; fin_cases i <;> simp [inl, vec1, vec2]
    have h1 := hN _ ⟨t,ht,rfl⟩ 1
    have h2 := he t ht
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    have e2 : ((N.pre inl).thenNet (.out snd)).eval (vec1 t) 0 = N.eval (vec2 t 0) 1 := by
      simp [Net.eval, snd, e1]
    rw [e2]
    have e3 : vec2 ((vec2 t 0) 0) ((vec2 t 0) 1 + p ((vec2 t 0) 0)) 1 = p t := by simp [vec2]
    have h1' : |N.eval (vec2 t 0) 1 - p t| < 800000/(L:ℝ)^4 := by rw [← e3]; exact h1
    calc |N.eval (vec2 t 0) 1 - f 0 t| ≤ |N.eval (vec2 t 0) 1 - p t| + |p t - f 0 t| := abs_sub_le _ _ _
      _ ≤ 800000/(L:ℝ)^4 + 105200000/(L:ℝ)^4 := add_le_add h1'.le h2
      _ = 106000000/(L:ℝ)^4 := by ring

def Mono (g : ℝ → ℝ) : Prop := Monotone g ∨ Antitone g

theorem mono_scale (c d : ℝ) {h : ℝ → ℝ} (hh : Mono h) : Mono fun t => c * h t + d := by
  rcases le_total 0 c with hc | hc <;> rcases hh with hm | hm
  · left; intro a b hab
    have h1 : h a ≤ h b := hm hab
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    show c * h a + d ≤ c * h b + d
    linarith
  · right; intro a b hab
    have h1 : h b ≤ h a := hm hab
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    show c * h b + d ≤ c * h a + d
    linarith
  · right; intro a b hab
    have h1 : h a ≤ h b := hm hab
    have h2 := mul_le_mul_of_nonpos_left h1 hc
    show c * h b + d ≤ c * h a + d
    linarith
  · left; intro a b hab
    have h1 : h b ≤ h a := hm hab
    have h2 := mul_le_mul_of_nonpos_left h1 hc
    show c * h a + d ≤ c * h b + d
    linarith

theorem mono_affine {i h : ℕ} (hi : i ≤ 1) (A : Aff i h) (g : ℝ → V i)
    (hg : ∀ j, Mono fun t => g t j) (j : Fin h) : Mono fun t => A (g t) j := by
  interval_cases i
  · left; intro a b _
    have : g a = g b := Subsingleton.elim _ _
    simp only [this, le_refl]
  · have key : ∀ x : V 1, A x j = A.linear (Pi.single 0 1) j * x 0 + A 0 j := by
      intro x
      have hx : x = x 0 • (Pi.single 0 1 : V 1) := by
        ext k; have hk : k = 0 := Subsingleton.elim _ _
        subst hk; simp
      have hd : A x = A.linear x + A 0 := congrFun A.decomp x
      rw [hd, Pi.add_apply]
      conv_lhs => rw [hx, map_smul]
      simp [mul_comm]
    have e : (fun t => A (g t) j) = fun t => A.linear (Pi.single 0 1) j * g t 0 + A 0 j :=
      funext fun t => key (g t)
    rw [e]
    exact mono_scale _ _ (hg 0)

theorem rho_mono {α : ℝ} (ha : 0 ≤ α) : Monotone (rho α) := fun _ _ h =>
  max_le_max h (mul_le_mul_of_nonneg_left h ha)

theorem net_mono {α : ℝ} (ha : 0 ≤ α) {i o : ℕ} (n : Net α i o) :
    i ≤ 1 → BoundWidth 1 n → ∀ g : ℝ → V i, (∀ j, Mono fun t => g t j) →
      ∀ j, Mono fun t => n.eval (g t) j := by
  induction n with
  | out A => intro hi _ g hg j; exact mono_affine hi A g hg j
  | @layer i h o A t ih =>
    intro hi hw g hg j
    refine ih (hw h (by simp [Net.widths])) (fun d hd => hw d (by simp [Net.widths, hd]))
      (fun s => act α (A (g s))) (fun k => ?_) j
    rcases mono_affine hi A g hg k with hm | hm
    · exact Or.inl fun a b hab => rho_mono ha (hm hab)
    · exact Or.inr fun a b hab => rho_mono ha (hm hab)

theorem narrow_one : ∃ c : ℝ, 0 < c ∧ ∃ f : Fin 1 → ℝ → ℝ, (∀ j, UnitC2 (f j)) ∧
    ∀ α : ℝ, 0 < α → α < 1 → ∀ n : Net α 1 1, BoundWidth 1 n →
      ∃ t ∈ seg, ∃ j, c ≤ |n.eval (vec1 t) j - f j t| := by
  refine ⟨1/16, by norm_num, fun _ t => t*(1-t)/2, fun _ => ⟨fun t => 1/2-t, fun _ => -1, continuousOn_const, ?_⟩, ?_⟩
  · intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
    · have h := ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).div_const 2
      have h' : HasDerivAt (fun t : ℝ => t*(1-t)/2) (1/2-x) x := by
        convert h using 1; simp; ring
      exact h'.hasDerivWithinAt
    · have h := (hasDerivAt_id x).const_sub (1/2:ℝ)
      exact h.hasDerivWithinAt
    · rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> linarith
  · intro α ha _ n hn
    by_contra! H
    have h0 := abs_lt.1 (H 0 ⟨le_refl _, by norm_num⟩ 0)
    have h1 := abs_lt.1 (H (1/2) ⟨by norm_num, by norm_num⟩ 0)
    have h2 := abs_lt.1 (H 1 ⟨by norm_num, le_refl _⟩ 0)
    norm_num at h0 h1 h2
    rcases net_mono ha.le n le_rfl hn vec1 (fun _ => Or.inl fun _ _ h => h) 0 with hm | hm
    · have := hm (show (1/2:ℝ) ≤ 1 by norm_num); simp only at this; linarith [h1.1, h2.2]
    · have := hm (show (0:ℝ) ≤ 1/2 by norm_num); simp only at this; linarith [h1.1, h0.2]

theorem rate_lower (m : ℕ) (hm : 1 ≤ m) (N : ℕ) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ L : ℕ, 1 ≤ L →
      ∃ f : Fin m → ℝ → ℝ, (∀ j, UnitC2 (f j)) ∧ ∀ n : Net α 1 m, BoundWidth N n → n.depth ≤ L →
        ∃ t ∈ seg, ∃ j, c/(L:ℝ)^4 ≤ |n.eval (vec1 t) j - f j t| := by
  obtain ⟨c,hc,H⟩ := CWL.rate_lower N hN
  refine ⟨c,hc,fun α ha hb L hL => ?_⟩
  obtain ⟨f,hf,h⟩ := H α ha hb L hL
  refine ⟨fun _ => f, fun _ => hf, fun n hn hd => ?_⟩
  let π : Aff m 1 := (LinearMap.funLeft ℝ ℝ (fun _ : Fin 1 => (⟨0,hm⟩ : Fin m))).toAffineMap
  obtain ⟨t,ht,hh⟩ := h (n.thenNet (.out π)) (by intro d hdm; apply hn; simpa [Net.widths] using hdm)
    (by simpa [Net.depth, Net.widths] using hd)
  refine ⟨t,ht,⟨0,hm⟩,?_⟩
  simpa [Net.eval, π, LinearMap.funLeft_apply] using hh

def w (m : ℕ) : ℕ := if m = 1 then 2 else if m = 2 then 3 else m

theorem critical_width (m : ℕ) (hm : 1 ≤ m) (h3 : m ≠ 3) :
    (∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Fin m → ℝ → ℝ, (∀ j, UnitC2 (f j)) →
      ∀ L : ℕ, 1 ≤ L → ∃ n : Net α 1 m, ExactWidth (w m) n ∧ n.depth ≤ L ∧
        ∀ t ∈ seg, ∀ j, |n.eval (vec1 t) j - f j t| ≤ C/(L:ℝ)^4) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ f : Fin m → ℝ → ℝ, (∀ j, UnitC2 (f j)) ∧ ∀ α : ℝ, 0 < α → α < 1 →
      ∀ n : Net α 1 m, BoundWidth (w m - 1) n → ∃ t ∈ seg, ∃ j, c ≤ |n.eval (vec1 t) j - f j t|) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ L : ℕ, 1 ≤ L →
      ∃ f : Fin m → ℝ → ℝ, (∀ j, UnitC2 (f j)) ∧ ∀ n : Net α 1 m, BoundWidth (w m) n → n.depth ≤ L →
        ∃ t ∈ seg, ∃ j, c/(L:ℝ)^4 ≤ |n.eval (vec1 t) j - f j t|) := by
  have hwpos : 1 ≤ w m := by unfold w; split_ifs <;> omega
  refine ⟨?_, ?_, rate_lower m hm (w m) hwpos⟩
  · rcases (by omega : m = 1 ∨ m = 2 ∨ 4 ≤ m) with rfl | rfl | h4
    · exact ⟨106000000, by norm_num, upper_one⟩
    · exact A2 ⟨105200000, by norm_num, planar⟩
    · have e : w m = m := by unfold w; split_ifs <;> omega
      rw [e]
      exact ⟨_, bound_pos m (by norm_num : (1:ℝ) ≤ 105200000), A_explicit 105200000 (by norm_num) premise m h4⟩
  · rcases (by omega : m = 1 ∨ m = 2 ∨ 4 ≤ m) with rfl | rfl | h4
    · exact narrow_one
    · exact B2
    · have e : w m = m := by unfold w; split_ifs <;> omega
      rw [e]
      obtain ⟨c,hc,f,hf,H⟩ := CW4.lower m h4
      exact ⟨c,hc,f,hf,fun α ha hb n hn => H α ha hb (m-1) (by omega) n hn⟩

theorem floor_105 : fourthFloor 105200000 = 101 :=
  fourthFloor_eq (by norm_num) (by norm_num) (by norm_num)

theorem bound_clean {m : ℕ} (hm : 4 ≤ m) : bound m 105200000 ≤ 15*10^7*((m:ℝ)+5)^4 := by
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  rw [bound, countedBound, floor_105]
  push_cast
  have hH : ((m:ℝ)+1+(22*19+6)/101)*(1+1/101) ≤ (1033/1000:ℝ)*((m:ℝ)+5) := by linarith
  have hpow := pow_le_pow_left₀
    (show 0 ≤ ((m:ℝ)+1+(22*19+6)/101)*(1+1/101) by positivity) hH 4
  have h3 : (0:ℝ) ≤ ((m:ℝ)+5)^4 := by positivity
  calc (6/5:ℝ)*105200000*(((m:ℝ)+1+(22*19+6)/101)*(1+1/101))^4
      ≤ (6/5:ℝ)*105200000*((1033/1000:ℝ)*((m:ℝ)+5))^4 :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = ((6/5:ℝ)*105200000*(1033/1000)^4)*((m:ℝ)+5)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) h3

theorem leaky_many (m : ℕ) (hm : 4 ≤ m) : UpperAt m (15*10^7*((m:ℝ)+5)^4) :=
  (A_explicit 105200000 (by norm_num) premise m hm).mono (bound_clean hm)

theorem leaky_four : UpperAt 4 (939917073581:ℝ) := by
  apply (A_explicit 105200000 (by norm_num) premise 4 (by omega)).mono
  rw [bound, countedBound, floor_105]
  norm_num

theorem relu_three (f : ℝ → ℝ) (hf : UnitC2 f) (L : ℕ) (hL : 1 ≤ L) :
    ∃ N : Net 0 1 1, ExactWidth 3 N ∧ N.depth ≤ L ∧
      ∀ x ∈ seg, |N.eval (vec1 x) 0 - f x| ≤ (70000:ℝ)/(L:ℝ)^4 := CW3.main_explicit f hf L hL

#print axioms critical_width
#print axioms rate_lower
#print axioms upper_one
#print axioms narrow_one
#print axioms leaky_many
#print axioms leaky_four
#print axioms relu_three
end CriticalWidth
