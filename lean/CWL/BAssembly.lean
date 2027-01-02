import CWL.Bumps
import CWL.BPack
import CWL.BScale
import CWL.BRate
import CWL.GridHits

/-! This module explicitly separates the geometric requirements from the
already finite counting/packing deduction. It is not a proof of BlockCount
or BadIntervals; those are intermediate theorems requiring separate proofs. -/

noncomputable section
open Finset
open scoped BigOperators
namespace CWL.BPack

abbrev GoodPred := ℕ → CW4.Net 0 1 1 → ℝ → ℝ → Prop

def scalar (n : CW4.Net 0 1 1) (x : ℝ) : ℝ := n.eval (CW4.vec1 x) 0

def baseline (x : ℝ) : ℝ := 1/4 + x/4

def signsOn {K : ℕ} (Good : GoodPred) (L : ℕ) (ε : ℝ) (x : Fin K → ℝ)
    (s : Finset (Fin K)) : Finset (↑sᶜ → Bool) := by
  classical
  exact Finset.univ.filter fun w =>
    ∃ n : CW4.Net 0 1 1, CW4.BoundWidth 2 n ∧ n.depth ≤ L ∧
      ∀ i : ↑sᶜ, Good L n ε (x i) ∧ w i = decide (baseline (x i) ≤ scalar n (x i))

/-- Missing geometric counting statement: a finite collection of polynomial
history/reset and rank-cut codes must bound these *actual* traces. -/
def BlockCount (Good : GoodPred) (C : ℕ) : Prop :=
  ∀ (M L K : ℕ) (ε : ℝ) (x : Fin K → ℝ) (s : Finset (Fin K)),
    0 < L → L ≤ M^4 → 0 < K → 0 < ε →
    (∀ i, x i ∈ CW4.seg) → StrictMono x →
    (signsOn Good L ε x s).card ≤ (K+M^4+2)^(C*M^6)

/-- Missing loop-deletion statement: outside the recorded original input
intervals (including isolated exceptional points), the geometrically defined
predicate Good holds. Input diameter 16ε of each scalar output fiber is enough. -/
def BadIntervals (Good : GoodPred) (C : ℕ) : Prop :=
  ∀ (L : ℕ) (ε : ℝ) (n : CW4.Net 0 1 1), 0 < L → 0 < ε → ε < 1/16 →
    CW4.BoundWidth 2 n → n.depth ≤ L →
    (∀ x ∈ CW4.seg, ∀ y ∈ CW4.seg, x ≤ y → scalar n x = scalar n y → y-x ≤ 16*ε) →
    ∃ (J : ℕ) (a b : Fin J → ℝ),
      J ≤ C*L^3 ∧ (∀ j, a j ≤ b j) ∧
        (∑ j : Fin J, (b j-a j)) ≤ (C:ℝ)*(L:ℝ)^3*ε ∧
        ∀ x ∈ CW4.seg, (∀ j, x ∉ Set.Icc (a j) (b j)) → Good L n ε x

theorem grid_in_seg {K D : ℕ} (hK : 0 < K) (hD : 0 < D) (i : Fin K) (r : Fin D) :
    gridPoint hD (i,r) ∈ CW4.seg := by
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  have hi : (i.val:ℝ)+1 ≤ K := by exact_mod_cast i.isLt
  have hi0 : (0:ℝ) ≤ i.val := by positivity
  have h := abs_le.mp (gridPoint_plateau hK hD (i,r))
  change 0 ≤ gridPoint hD (i,r) ∧ gridPoint hD (i,r) ≤ 1
  constructor
  · refine nonneg_of_mul_nonneg_right ?_ hk
    linarith
  · apply (mul_le_mul_iff_right₀ hk).mp
    linarith

theorem grid_strictMono {K D : ℕ} (hK : 0 < K) (hD : 0 < D) (r : Fin D) :
    StrictMono (fun i : Fin K => gridPoint hD (i,r)) := by
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  intro i j hij
  have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  have hp := abs_le.mp (gridPoint_plateau hK hD (i,r))
  have hq := abs_le.mp (gridPoint_plateau hK hD (j,r))
  exact (mul_lt_mul_iff_right₀ hk).mp (by linarith)

theorem bad_subgrid {K D J : ℕ} (hK : 0<K) (hD : 0<D)
    (a b : Fin J → ℝ) (hab : ∀ j, a j ≤ b j) :
    ∃ (r : Fin D) (s : Finset (Fin K)), (∀ i, i ∉ s → ∀ j, gridPoint hD (i,r) ∉ Set.Icc (a j) (b j)) ∧
      (s.card:ℝ) ≤ (J:ℝ)/D + 4*(K:ℝ)*∑ j, (b j-a j) := by
  classical
  obtain ⟨r,hr⟩ := exists_grid_offset hK hD a b hab
  let s : Finset (Fin K) := univ.filter (fun i => ∃ j, gridPoint hD (i,r) ∈ Set.Icc (a j) (b j))
  let e : Fin K ↪ Fin K × Fin D := ⟨fun i => (i,r), by intro i j h; exact congrArg Prod.fst h⟩
  have hc : s.card ≤ ((Finset.univ : Finset (Fin K × Fin D)).filter
      (fun p => (∃ j, gridPoint hD p ∈ Set.Icc (a j) (b j)) ∧ p.2 = r)).card := by
    rw [← card_map e]
    apply card_le_card
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
    have hi' : ∃ j, gridPoint hD (i,r) ∈ Set.Icc (a j) (b j) := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,hi',rfl⟩
  refine ⟨r,s,fun i hi j hj => hi (mem_filter.mpr ⟨mem_univ _,⟨j,hj⟩⟩),?_⟩
  exact (show (s.card:ℝ) ≤ _ by exact_mod_cast hc).trans hr

/-- Complete implication from explicit intermediate geometric/counting lemmas
to the width-two approximation lower bound. Their proofs remain obligations,
not extra assumptions of any final unconditional theorem. -/
theorem lower_from_geometry (Good : GoodPred) (C : ℕ)
    (hbi : BadIntervals Good C) (hbc : BlockCount Good C) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ f : ℝ → ℝ, CW4.UnitC2 f ∧ ∀ n : CW4.Net 0 1 1,
        CW4.BoundWidth 2 n → n.depth ≤ L →
          ∃ x ∈ CW4.seg, c/(L:ℝ)^((7:ℝ)/2) ≤ |scalar n x-f x| := by
  classical
  obtain ⟨b,hb,pack⟩ := bump_plateau
  obtain ⟨H,hH,hpar⟩ := dyadic_parameters (C+1)
  let a : ℝ := min (b/16) (1/32)
  have ha : 0<a := lt_min (by positivity) (by norm_num)
  obtain ⟨c,hc,hRate⟩ := rate_of_scale H hH a ha
  refine ⟨c,hc,?_⟩
  intro L hL
  have hL0 : 0<L := by omega
  obtain ⟨j,hML,hLM⟩ := dyadic_fourth L hL0
  let M := 2^j
  let m := H*M^7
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
  have hcE : c/(L:ℝ)^((7:ℝ)/2) ≤ ε := by
    simpa [ε,K,m,Nat.mul_assoc] using hRate L M hL0 hM hLM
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

#print axioms grid_in_seg
#print axioms bad_subgrid
#print axioms lower_from_geometry

end CWL.BPack
