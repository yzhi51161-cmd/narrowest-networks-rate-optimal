import CW4.Basic

/-! Rounding a scalar depth budget without a spurious factor 16. -/
noncomputable section
namespace CW4
open Set

/-- Integer unit of scale for a fourth-order budget. -/
def fourthFloor (C : ℝ) : ℕ := ⌊Real.sqrt (Real.sqrt C)⌋₊

private theorem fourthRoot_pow {C : ℝ} (hC : 0 ≤ C) :
    (Real.sqrt (Real.sqrt C))^4 = C := by
  calc
    _ = ((Real.sqrt (Real.sqrt C))^2)^2 := by ring
    _ = C := by rw [Real.sq_sqrt (Real.sqrt_nonneg C), Real.sq_sqrt hC]

theorem fourthFloor_eq {C : ℝ} {s : ℕ} (hC : 0 ≤ C) (hs : (s:ℝ)^4 ≤ C)
    (hu : C < ((s:ℝ)+1)^4) : fourthFloor C = s := by
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).2
  rw [← fourthRoot_pow hC] at hs hu
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.sqrt_nonneg _) hs,
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hu⟩

theorem fourthFloor_spec {C : ℝ} (hC : 1 ≤ C) :
    1 ≤ fourthFloor C ∧ (fourthFloor C : ℝ)^4 ≤ C ∧
    C < ((fourthFloor C : ℝ)+1)^4 := by
  have ht := fourthRoot_pow (show 0 ≤ C by linarith)
  have hr : (1:ℝ) ≤ Real.sqrt (Real.sqrt C) := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.sqrt_nonneg _)
    simpa only [one_pow, ht] using hC
  refine ⟨(Nat.le_floor_iff (Real.sqrt_nonneg _)).2 (by simpa using hr), ?_, ?_⟩
  · calc
      (fourthFloor C : ℝ)^4 ≤ (Real.sqrt (Real.sqrt C))^4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) _
      _ = C := ht
  · calc
      C = (Real.sqrt (Real.sqrt C))^4 := ht.symm
      _ < _ := pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (Real.sqrt_nonneg _) (by decide)

/-- A, B, c count scalar calls, periodic waves, and other layers. -/
def countedBound (a b c : ℕ) (C : ℝ) : ℝ :=
  (6/5:ℝ)*C*(((a:ℝ) + (22*(b:ℝ)+(c:ℝ))/(fourthFloor C : ℝ))*
    (1+1/(fourthFloor C : ℝ)))^4

private theorem succ_le_dyadic (t : ℕ) : (t:ℝ)+1 ≤ (2:ℝ)^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [show (1:ℝ) ≤ (2:ℝ)^t from one_le_pow₀ (by norm_num)]

/-- This linear majorant is used only to bound the least valid dyadic window;
    the actually required number of folds is logarithmic. -/
theorem explicit_fold_window {C : ℝ} {s n : ℕ} (hC : 0 < C) (hs : 0 < s)
    (hpow : (s:ℝ)^4 ≤ C) :
    20*(n:ℝ)^4/C + 12 ≤ (2:ℝ)^(7+4*(n/s)-2) := by
  let t := n/s
  have hin : n < s*(t+1) := Nat.lt_mul_div_succ n hs
  have hreal : (n:ℝ) ≤ (s:ℝ)*((t:ℝ)+1) := by exact_mod_cast hin.le
  have hn : (n:ℝ) ≤ (s:ℝ)*(2:ℝ)^t :=
    hreal.trans (mul_le_mul_of_nonneg_left (succ_le_dyadic t) (Nat.cast_nonneg s))
  have hz := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 4
  rw [mul_pow] at hz
  have hdiv : (n:ℝ)^4/C ≤ ((2:ℝ)^t)^4 := (div_le_iff₀ hC).2 (by
    calc
      _ ≤ (s:ℝ)^4*((2:ℝ)^t)^4 := hz
      _ ≤ C*((2:ℝ)^t)^4 := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := mul_comm _ _)
  have ho : (1:ℝ) ≤ ((2:ℝ)^t)^4 :=
    one_le_pow₀ (one_le_pow₀ (by norm_num))
  rw [show 7+4*(n/s)-2 = t*4+5 by dsimp only [t]; omega, pow_add, pow_mul]
  rw [show (2:ℝ)^5 = 32 by norm_num, mul_div_assoc]
  linarith only [hdiv,ho]

/-- Sharper budget for a one-layer fold: choose the first small dyadic
windows explicitly, avoiding a loose logarithmic majorant near n=s. -/
theorem wave_window22 {C : ℝ} {s n : ℕ} (hC : 0<C) (hs : 0<s)
    (hpow : (s:ℝ)^4≤C) (hn : s≤n) :
    ∃ k : ℕ, 2≤k ∧ 20*(n:ℝ)^4/C+12≤(2:ℝ)^(k-2) ∧
      ((6+2*k:ℕ):ℝ)≤22*((n:ℝ)/(s:ℝ)) := by
  have hsr : 0<(s:ℝ) := by exact_mod_cast hs
  let x : ℝ := (n:ℝ)/(s:ℝ)
  have hx : 1≤x := by
    dsimp [x]; rw [le_div_iff₀ hsr,one_mul]; exact_mod_cast hn
  have hd : (n:ℝ)^4/C≤x^4 := by
    dsimp [x]; rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  by_cases h : x≤6/5
  · refine ⟨8,by omega,?_,?_⟩
    · have he := pow_le_pow_left₀ (show 0≤x by linarith) h 4
      norm_num at he ⊢
      rw [mul_div_assoc]
      linarith only [hd,he]
    · change (22:ℝ)≤22*x; linarith only [hx]
  by_cases h' : x≤3/2
  · refine ⟨9,by omega,?_,?_⟩
    · have he := pow_le_pow_left₀ (show 0≤x by linarith) h' 4
      norm_num at he ⊢
      rw [mul_div_assoc]
      linarith only [hd,he]
    · change (24:ℝ)≤22*x
      linarith only [lt_of_not_ge h]
  refine ⟨7+4*(n/s),by omega,explicit_fold_window hC hs hpow,?_⟩
  have hq : ((n/s:ℕ):ℝ)≤x := by
    dsimp [x]; rw [le_div_iff₀ hsr]; exact_mod_cast Nat.div_mul_le_self n s
  change ((6+2*(7+4*(n/s)):ℕ):ℝ)≤22*x
  push_cast
  linarith only [hq,lt_of_not_ge h']

/-- Uniform conversion of the per-scale compiler to the all-depth theorem. -/
theorem rate_from_count {C α : ℝ} {m a b c : ℕ} {f : Fin m → ℝ → ℝ}
    (hC : 1≤C) (ha : 0<a) (hf : ∀ j, UnitC2 (f j))
    (build : ∀ n k : ℕ, 1≤n → C≤(n:ℝ)^4 → 2≤k →
      20*(n:ℝ)^4/C+12 ≤ (2:ℝ)^(k-2) →
      ∃ net : Net α 1 m, ExactWidth m net ∧ net.depth ≤ a*n+b*(6+2*k)+c ∧
        ∀ t∈seg, ∀ j, |net.eval (vec1 t) j-f j t| ≤ (6/5:ℝ)*C/(n:ℝ)^4)
    (L : ℕ) (hL : 1≤L) :
    ∃ net : Net α 1 m, ExactWidth m net ∧ net.depth ≤ L ∧ ∀ t∈seg, ∀ j,
      |net.eval (vec1 t) j-f j t| ≤ countedBound a b c C/(L:ℝ)^4 := by
  classical
  let s := fourthFloor C
  obtain ⟨hs', hs4', hsnext'⟩ := fourthFloor_spec hC
  have hs : 0<s := hs'
  have hs4 : (s:ℝ)^4 ≤ C := hs4'
  have hsnext : C < ((s:ℝ)+1)^4 := hsnext'
  let D : ℝ := (a:ℝ)+(22*(b:ℝ)+(c:ℝ))/(s:ℝ)
  let H : ℝ := D*(1+1/(s:ℝ))
  have hsr : 0<(s:ℝ) := by exact_mod_cast hs
  have hD : 0<D := by dsimp [D]; positivity
  have hH : 0<H := by dsimp [H]; positivity
  have hLr : 0<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hE : 0 < (6/5:ℝ)*C := by linarith
  have hBound : countedBound a b c C = (6/5:ℝ)*C*H^4 := rfl
  let n := ⌊(L:ℝ)/D⌋₊
  have hnL : D*(n:ℝ) ≤ (L:ℝ) := by
    have h := (le_div_iff₀ hD).1 (Nat.floor_le (show 0 ≤ (L:ℝ)/D by positivity))
    simpa [n,mul_comm] using h
  have hLn : (L:ℝ) < D*((n:ℝ)+1) := by
    have h := (div_lt_iff₀ hD).1 (Nat.lt_floor_add_one ((L:ℝ)/D))
    simpa [n,mul_comm] using h
  by_cases hsmall : n ≤ s
  · have hn : (n:ℝ) ≤ s := by exact_mod_cast hsmall
    have hLe : (L:ℝ) ≤ H*(s:ℝ) := by
      calc
        _ ≤ D*((n:ℝ)+1) := hLn.le
        _ ≤ D*((s:ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) hD.le
        _ = _ := by dsimp only [H]; field_simp [hsr.ne']
    have hOne : 1 ≤ countedBound a b c C/(L:ℝ)^4 := by
      apply (le_div_iff₀ (by positivity)).2
      rw [one_mul, hBound]
      calc
        _ ≤ (H*(s:ℝ))^4 := pow_le_pow_left₀ hLr.le hLe _
        _ = (s:ℝ)^4*H^4 := by ring
        _ ≤ C*H^4 := mul_le_mul_of_nonneg_right hs4 (by positivity)
        _ ≤ (6/5:ℝ)*C*H^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine ⟨Net.out (AffineMap.const ℝ (V 1) (0 : V m)),
      by simp [ExactWidth, Net.widths], by simp [Net.depth,Net.widths], ?_⟩
    intro t ht j
    obtain ⟨_,_,_,hd⟩ := hf j
    simpa [Net.eval, abs_neg] using ((hd t ht).2.2.1).trans hOne
  · have hn : s+1 ≤ n := by omega
    have hn' : (s:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := by linarith
    have hCpow := hsnext.le.trans (pow_le_pow_left₀ (by positivity) hn' 4)
    let fits : ℕ → Prop := fun k => 2≤k ∧ 20*(n:ℝ)^4/C+12 ≤ (2:ℝ)^(k-2)
    have hmajor : fits (7+4*(n/s)) :=
      ⟨by omega, explicit_fold_window (by linarith) hs hs4⟩
    have hex : ∃ k, fits k := ⟨_,hmajor⟩
    let k := Nat.find hex
    have hk : fits k := Nat.find_spec hex
    obtain ⟨k',hk',hw',hc'⟩ := wave_window22 (by linarith : 0<C) hs hs4 (by omega : s≤n)
    have hkle : k≤k' := Nat.find_min' hex ⟨hk',hw'⟩
    have hlev : ((6+2*k:ℕ):ℝ)≤((6+2*k':ℕ):ℝ) := by
      exact_mod_cast (show 6+2*k≤6+2*k' by omega)
    have hwave := hlev.trans hc'
    obtain ⟨net, hw, hd, hval⟩ := build n k (by omega) hCpow hk.1 hk.2
    have hdN : (net.depth:ℝ) ≤
        (a:ℝ)*(n:ℝ)+(b:ℝ)*((6+2*k:ℕ):ℝ)+(c:ℝ) := by exact_mod_cast hd
    have hdB : (a:ℝ)*(n:ℝ)+(b:ℝ)*((6+2*k:ℕ):ℝ)+(c:ℝ) ≤ D*(n:ℝ) := by
      have hns : (s:ℝ)≤n := by linarith
      have hfold : ((6+2*k:ℕ):ℝ)*(s:ℝ)≤22*(n:ℝ) := by
        have hh := mul_le_mul_of_nonneg_right hwave hsr.le
        rwa [show (22*((n:ℝ)/(s:ℝ)))*(s:ℝ)=22*(n:ℝ) by field_simp [hsr.ne'] <;> ring] at hh
      have h1 := mul_le_mul_of_nonneg_left hfold (Nat.cast_nonneg b)
      have h2 := mul_le_mul_of_nonneg_left hns (Nat.cast_nonneg c)
      apply (mul_le_mul_iff_of_pos_right hsr).mp
      calc
        _ ≤ (a:ℝ)*(n:ℝ)*(s:ℝ)+(22*(b:ℝ)+(c:ℝ))*(n:ℝ) := by nlinarith only [h1,h2]
        _ = _ := by dsimp [D]; field_simp [hsr.ne']
    have hratio : (n:ℝ)+1 ≤ (1+1/(s:ℝ))*(n:ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hsr).mp
      calc
        _ ≤ ((s:ℝ)+1)*(n:ℝ) := by nlinarith only [hn']
        _ = _ := by field_simp [hsr.ne']
    have hLe : (L:ℝ) ≤ H*(n:ℝ) := by
      calc
        _ ≤ D*((n:ℝ)+1) := hLn.le
        _ ≤ D*((1+1/(s:ℝ))*(n:ℝ)) := mul_le_mul_of_nonneg_left hratio hD.le
        _ = _ := by dsimp only [H]; ring
    have herr : (6/5:ℝ)*C/(n:ℝ)^4 ≤ countedBound a b c C/(L:ℝ)^4 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      rw [hBound]
      calc
        _ ≤ (6/5:ℝ)*C*(H*(n:ℝ))^4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLr.le hLe _) hE.le
        _ = _ := by ring
    exact ⟨net,hw,by exact_mod_cast hdN.trans (hdB.trans hnL),fun t ht j => (hval t ht j).trans herr⟩

theorem fourthFloor_large : fourthFloor (10^13) = 1778 :=
  fourthFloor_eq (by norm_num) (by norm_num) (by norm_num)

theorem fourthFloor_small : fourthFloor (2*10^10) = 376 :=
  fourthFloor_eq (by norm_num) (by norm_num) (by norm_num)

/-- These bounds are rounded upwards from exact rationals, not computed by
floating point. The main theorem must still instantiate the actual counts. -/
theorem count16_33_10_large :
    countedBound 16 33 10 (10^13) ≤ 988914203890412887 := by
  rw [countedBound, fourthFloor_large]
  norm_num

theorem count5_27_8_large :
    countedBound 5 27 8 (10^13) ≤ 13273561068743908 := by
  rw [countedBound, fourthFloor_large]
  norm_num

theorem count5_27_8_small :
    countedBound 5 27 8 (2*10^10) ≤ 133407811800218 := by
  rw [countedBound, fourthFloor_small]
  norm_num

end CW4
