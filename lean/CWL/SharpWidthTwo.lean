import CWL.BScale
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import CWL.BAssembly
import CWL.AllWidthTwo

/-! Sharp dyadic width-two packing: preserve the one logarithm from the
Warren code count, instead of paying an extra fractional power of depth. -/
set_option maxHeartbeats 800000
noncomputable section
namespace CWL.BPack

private theorem sharp_exponent_aux (C H d j X : ℕ) (hx : 0<X)
    (coef : C+12+(d+12)*C<8*H) :
    C+12*j+(d+5+7*j)*(C*X) < 8*(H*X*(j+1)) := by
  have a : C+12*j ≤ (C+12)*(j+1) := by nlinarith only [Nat.zero_le (C*j)]
  have b : d+5+7*j ≤ (d+12)*(j+1) := by nlinarith only [Nat.zero_le (d*j),Nat.zero_le j]
  have p := Nat.mul_lt_mul_of_pos_right coef (Nat.mul_pos (Nat.succ_pos j) hx)
  calc
    _ ≤ ((C+12)*(j+1))*X+((d+12)*(j+1))*(C*X) :=
      Nat.add_le_add (a.trans (Nat.le_mul_of_pos_right _ hx)) (Nat.mul_le_mul_right _ b)
    _ = (C+12+(d+12)*C)*((j+1)*X) := by ring
    _ < (8*H)*((j+1)*X) := p
    _ = _ := by ring

private theorem sharp_small_aux (C H j X : ℕ) (hX : 0<X) (hs : C+2 ≤ H) :
    let m := H*X*(j+1)
    let K := 16*m
    2*K+C*(X*X) ≤ m*K := by
  intro m K
  have hH : 0<H := by omega
  have h1 : 2+C*X ≤ H*X := by nlinarith only [Nat.mul_le_mul_right X hs,hX]
  have hm : H*X ≤ m := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hk : X ≤ K := (Nat.le_mul_of_pos_left _ hH).trans (hm.trans (Nat.le_mul_of_pos_left _ (by decide)))
  calc
    _ = 2*K+(C*X)*X := by ring
    _ ≤ 2*K+(C*X)*K := Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _
    _ = (2+C*X)*K := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (h1.trans hm)

theorem sharp_dyadic_parameters (C : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ j : ℕ,
      let M := 2^j
      let m := H*M^6*(j+1)
      let K := 16*m
      ∀ D T t : ℕ, D ≤ C*M^12 → T ≤ (K+M^4+2)^(C*M^6) →
      t*K ≤ 2*K + C*M^12 →
      D*T < 2^(8*m) ∧ t ≤ m := by
  let d := 2*(C+16)
  let H := 2^d
  have hH : 0 < H := Nat.two_pow_pos d
  have hlarge : (C+16)^2 ≤ H := by
    have hh := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=C+16))) 2
    simpa only [H,d,←pow_mul,Nat.mul_comm] using hh
  refine ⟨H,hH,?_⟩
  intro j
  let M := 2^j
  let m := H*M^6*(j+1)
  let K := 16*m
  change ∀ D T t : ℕ, D ≤ C*M^12 → T ≤ (K+M^4+2)^(C*M^6) →
    t*K ≤ 2*K + C*M^12 → D*T < 2^(8*m) ∧ t ≤ m
  intro D T t hD hT ht
  have hM : 0<M := Nat.two_pow_pos j
  have hj : j+1 ≤ M := Nat.lt_two_pow_self
  have h6 : 0<M^6 := pow_pos hM _
  have h7 : 0<M^7 := pow_pos hM _
  have h47 : M^4 ≤ M^7 := Nat.pow_le_pow_right hM (by decide)
  have mm : m ≤ H*M^7 := by
    calc m ≤ H*M^6*M := Nat.mul_le_mul_left _ hj
         _ = _ := by ring
  have hbase : K+M^4+2 ≤ 2^(d+5+7*j) := by
    have hupper : K+M^4+2 ≤ (32*H)*M^7 := by
      have hHH : M^7 ≤ H*M^7 := Nat.le_mul_of_pos_left _ hH
      dsimp only [K]
      nlinarith only [mm,h47,hHH,h7]
    have heq : (32*H)*M^7 = 2^(d+5+7*j) := by
      dsimp only [H,M];rw [pow_add,pow_add,Nat.mul_comm 7 j,Nat.pow_mul];ring
    exact heq ▸ hupper
  have hTb := hT.trans (Nat.pow_le_pow_left hbase _)
  rw [←Nat.pow_mul] at hTb
  have hDb : D ≤ 2^(C+12*j) := by
    have h := hD.trans (Nat.mul_le_mul_right (M^12) (Nat.le_of_lt Nat.lt_two_pow_self : C ≤ 2^C))
    simpa only [M,pow_add,←pow_mul,Nat.mul_comm j 12] using h
  have he := Nat.mul_le_mul hDb hTb
  rw [←Nat.pow_add] at he
  constructor
  · refine he.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) ?_)
    have coeff : C+12+(d+12)*C < 8*H := by dsimp [d];nlinarith only [hlarge]
    exact sharp_exponent_aux C H d j (M^6) h6 coeff
  · have hlarge' : C+2 ≤ H := by nlinarith only [hlarge,Nat.zero_le (C*C)]
    have h₃ := sharp_small_aux C H j (M^6) h6 hlarge'
    change 2*K+C*(M^6*M^6) ≤ m*K at h₃
    rw [←pow_add] at h₃
    have ok : 0<K := Nat.mul_pos (by decide : 0<16)
      (Nat.mul_pos (Nat.mul_pos hH h6) (Nat.succ_pos j))
    exact Nat.le_of_mul_le_mul_right (ht.trans h₃) ok

theorem sharp_rate_scale (H : ℕ) (hH : 0<H) (a : ℝ) (ha : 0<a) :
    ∃ c : ℝ, 0<c ∧ ∀ L j : ℕ, 0<L → (2^j)^4 ≤ 16*L →
      c / ((L:ℝ)^3 * (Real.log (L+2:ℝ))^2) ≤ 
        a / ((16 * (H*(2^j)^6*(j+1)) : ℕ) : ℝ)^2 := by
  let q := 6/Real.log 2
  have log2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0<q := div_pos (by norm_num) log2
  let E := (16*(H:ℝ))^2*16^3*q^2
  have hE : 0<E := by dsimp [E];positivity
  refine ⟨a/E,div_pos ha hE,?_⟩
  intro L j hL hscale
  let M := (2:ℝ)^j
  have hl : 0<(L:ℝ) := by exact_mod_cast hL
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have h4 : M^4 ≤ 16*(L:ℝ) := by dsimp [M];exact_mod_cast hscale
  have h16 : M ≤ 16*(L:ℝ) := (by simpa using (pow_le_pow_right₀ hM (by decide : 1 ≤ 4)) : M ≤ M^4).trans h4
  have logL := Real.log_le_log hl (show (L:ℝ) ≤ L+2 by linarith)
  have log2' := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ L+2 by linarith)
  have hj := Real.log_le_log (by positivity : 0<M) h16
  rw [Real.log_mul (by norm_num) hl.ne'] at hj
  change Real.log ((2:ℝ)^j) ≤ _ at hj
  rw [Real.log_pow,show (16:ℝ)=2^4 by norm_num,Real.log_pow] at hj
  have hJ : (j:ℝ)+1 ≤ q * Real.log (L+2) := by
    change (j:ℝ)+1 ≤ (6 / Real.log 2) * Real.log (L+2)
    rw [div_mul_eq_mul_div,le_div_iff₀ log2]
    push_cast at hj
    linarith
  have hm12 : M^12 ≤ 16^3*(L:ℝ)^3 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ M^4) h4 3
    simpa only [←pow_mul,mul_pow] using h
  have hJ₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1) hJ 2
  have hd := mul_le_mul hm12 hJ₂ (by positivity) (by positivity)
  rw [div_div]
  apply div_le_div_of_nonneg_left ha.le (by positivity)
  push_cast
  calc
    (16*((H:ℝ)*((2:ℝ)^j)^6*((j:ℝ)+1)))^2 =
        (16*(H:ℝ))^2*(M^12*((j:ℝ)+1)^2) := by dsimp [M];ring
    _ ≤ (16*(H:ℝ))^2*((16^3*(L:ℝ)^3)*(q*Real.log (L+2))^2) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by dsimp [E];ring

#print axioms sharp_dyadic_parameters
#print axioms sharp_rate_scale
end CWL.BPack

noncomputable section
open Finset
open scoped BigOperators
namespace CWL.BPack

theorem sharp_lower_from_geometry (Good : GoodPred) (C : ℕ)
    (hbi : BadIntervals Good C) (hbc : BlockCount Good C) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ f : ℝ → ℝ, CW4.UnitC2 f ∧ ∀ n : CW4.Net 0 1 1,
        CW4.BoundWidth 2 n → n.depth ≤ L →
          ∃ x ∈ CW4.seg, c/((L:ℝ)^3*(Real.log (L+2:ℝ))^2) ≤ |scalar n x-f x| := by
  classical
  obtain ⟨b,hb,pack⟩ := bump_plateau
  obtain ⟨H,hH,hpar⟩ := sharp_dyadic_parameters (C+1)
  let a : ℝ := min (b/16) (1/32)
  have ha : 0<a := lt_min (by positivity) (by norm_num)
  obtain ⟨c,hc,hRate⟩ := sharp_rate_scale H hH a ha
  refine ⟨c,hc,?_⟩
  intro L hL
  have hL0 : 0<L := by omega
  obtain ⟨j,hML,hLM⟩ := dyadic_fourth L hL0
  let M := 2^j
  let m := H*M^6*(j+1)
  let K := 16*m
  let D := (C+1)*M^12
  let T := (K+M^4+2)^((C+1)*M^6)
  let ε := a/(K:ℝ)^2
  have hM : 0<M := Nat.two_pow_pos _
  have hK : 0<K := by dsimp [K,m]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  have hk1 : (1:ℝ)≤K := by exact_mod_cast hK
  have hε : 0<ε := div_pos ha (by positivity)
  have hE : ε<1/16 := by
    have ha' : a ≤ 1/32 := min_le_right _ _
    have hk2 : (1:ℝ) ≤ (K:ℝ)^2 := by nlinarith
    dsimp only [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let seen (r : Fin D) (s : Finset (Fin K)) := signsOn Good L ε (fun i => gridPoint hD (i,r)) s
  have hseen (r : Fin D) (s : Finset (Fin K)) : (seen r s).card ≤ T := by
    have h := hbc M L K ε _ s hL0 hML hK hε
      (fun i => grid_in_seg hK hD i r) (grid_strictMono hK hD r)
    exact h.trans (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_right _ (by omega : C≤C+1)))
  have hparams (t : ℕ) (ht : t*K ≤ 2*K + (C+1)*M^12) :
      D*T < 2^(8*m) ∧ t ≤ m :=
    hpar j D T t le_rfl le_rfl ht
  obtain ⟨w,miss⟩ := exists_uncovered m D m T le_rfl
    (hparams 0 (by simp)).1 seen (fun r s _ => hseen r s)
  obtain ⟨g,hg,hgplateau⟩ := pack K hK w
  let f (x : ℝ) := baseline x + g x/8
  refine ⟨f,(tilt_witness hg).1,?_⟩
  intro n hn hd
  by_contra! contra
  have hcE : c/((L:ℝ)^3*(Real.log (L+2:ℝ))^2) ≤ ε := by
    simpa [ε,K,m,M,Nat.mul_assoc] using hRate L j hL0 hLM
  have hclose : ∀ x ∈ CW4.seg, |scalar n x-f x| ≤ ε :=
    fun x hx => (contra x hx).le.trans hcE
  have hfib : ∀ x ∈ CW4.seg, ∀ y ∈ CW4.seg, x ≤ y →
      scalar n x = scalar n y → y-x ≤ 16*ε :=
    fun x hx y hy hxy heq => short_fiber hg hclose hx hy hxy heq
  obtain ⟨J,u,v,hJ,huv,hLength,hGood⟩ := hbi L ε n hL0 hε hE hn hd hfib
  obtain ⟨r,s,havoid,hs⟩ := bad_subgrid hK hD u v huv
  have hJ' : J ≤ D := by
    have hMpow : L^3 ≤ M^12 := by
      have h := Nat.pow_le_pow_left hML 3
      rwa [← pow_mul] at h
    exact hJ.trans ((Nat.mul_le_mul_left C hMpow).trans (Nat.mul_le_mul_right _ (by omega)))
  have hJ'' : (J:ℝ)/D ≤ 1 := by
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hJ')
  have hML' : (L:ℝ)^3 ≤ (M:ℝ)^12 := by
    have h := Nat.pow_le_pow_left hML 3
    rw [← pow_mul] at h
    exact_mod_cast h
  have hbnd : 4*(K:ℝ) * (∑ j : Fin J, (v j-u j)) * (K:ℝ) ≤ (C:ℝ)*(M:ℝ)^12 := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLength (by positivity : (0:ℝ)≤4*(K:ℝ))) hk.le
    have heq : 4*(K:ℝ)*((C:ℝ)*(L:ℝ)^3*ε)*(K:ℝ) = 4*a*((C:ℝ)*(L:ℝ)^3) := by
      dsimp only [ε]
      field_simp [hk.ne'] <;> ring
    rw [heq] at hh
    have haa : 4*a ≤ 1 := by linarith [min_le_right (b/16) (1/32:ℝ)]
    have h₂ := mul_le_mul_of_nonneg_right haa (by positivity : (0:ℝ) ≤ (C:ℝ)*(L:ℝ)^3)
    calc
      _ ≤ _ := hh
      _ ≤ (C:ℝ)*(L:ℝ)^3 := by simpa using h₂
      _ ≤ _ := mul_le_mul_of_nonneg_left hML' (by positivity)
  have hsK : s.card*K ≤ 2*K+(C+1)*M^12 := by
    have hh := mul_le_mul_of_nonneg_right (hs.trans (add_le_add_right hJ'' _)) hk.le
    have h' : (s.card:ℝ)*(K:ℝ) ≤ 2*(K:ℝ)+(C+1:ℝ)*(M:ℝ)^12 := by
      nlinarith [mul_nonneg (show (0:ℝ)≤M by positivity) hk.le,
        show (0:ℝ) ≤ (M:ℝ)^12 by positivity, hbnd]
    exact_mod_cast h'
  have hs_m := (hparams s.card hsK).2
  apply miss r s hs_m
  apply mem_filter.mpr
  refine ⟨mem_univ _,n,hn,hd,fun i => ⟨?_,?_⟩⟩
  · exact hGood _ (grid_in_seg hK hD i r) (havoid i (mem_compl.mp i.property))
  · let z := gridPoint hD (i.val,r)
    have hclose' : |scalar n z - (baseline z + g z/8)| ≤ ε := hclose _ (grid_in_seg hK hD i r)
    have hh := abs_le.mp hclose'
    have gx := hgplateau i z (gridPoint_plateau hK hD (i,r))
    have margin : ε ≤ b/(16*(K:ℝ)^2) := by
      dsimp only [ε]
      calc
        _ ≤ (b/16)/(K:ℝ)^2 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = _ := by ring
    have hhpos : b/(16*(K:ℝ)^2) > 0 := by positivity
    have heq : b/(K:ℝ)^2/8 = 2*(b/(16*(K:ℝ)^2)) := by ring
    change w i = decide (baseline z ≤ scalar n z)
    cases hwi : w i with
    | false =>
      have hgx : g z = -(b/(K:ℝ)^2) := by simpa [hwi] using gx
      have ht : scalar n z < baseline z := by rw [hgx] at hh; linarith [hh.2]
      simp [not_le.mpr ht]
    | true =>
      have hgx : g z = b/(K:ℝ)^2 := by simpa [hwi] using gx
      have ht : baseline z ≤ scalar n z := by rw [hgx] at hh; linarith [hh.1]
      simp [ht]

#print axioms sharp_lower_from_geometry
end CWL.BPack

noncomputable section
namespace CWL
open Geometry

/-- The logarithmically sharper uniform lower rate for the same actual networks. -/
theorem relu_width_two_sharp (hw : WarrenBound) :
    ∃ c : ℝ, 0<c ∧ ∀ L : ℕ, 1≤L →
      ∃ f : ℝ → ℝ, CW4.UnitC2 f ∧ ∀ n : CW4.Net 0 1 1,
        CW4.BoundWidth 2 n → n.depth≤L →
          ∃ x ∈ CW4.seg, c/((L:ℝ)^3*(Real.log (L+2:ℝ))^2) ≤ |BPack.scalar n x-f x| := by
  let T := fun (L:ℕ) (w : Coord 2 L→ℝ) (h : DistinctEnds w) => Classical.choice (actual_spine_exists w h)
  let F := fun L w h=>(T L w h).trace.family
  let G := gatedGood 100 F
  have hbi : BPack.BadIntervals (pullGood G) 1600 := pull_badIntervals _ _ (gatedGood_badIntervals 100 F)
  obtain ⟨q,hq⟩ := blockCount_of_physical hw G (geometry_of_spines T)
  exact BPack.sharp_lower_from_geometry (pullGood G) (max 1600 q)
    (badIntervals_mono (le_max_left ..) hbi) (blockCount_mono (le_max_right ..) hq)

#print axioms relu_width_two_sharp
end CWL
