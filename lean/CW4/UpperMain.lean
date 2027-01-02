import CW4.EncodeNet
import CW4.DecodeNet
import CW4.CodeCorrect
import CW4.ProfilesNet
import CW4.Rate

noncomputable section
namespace CW4.Upper
open Set
set_option maxHeartbeats 3500000

/-- A single joint construction for arbitrary output dimension and every
    slope. All depth budgets are fixed before the spline, grid phases,
    transition widths, and accuracy parameters are selected. -/
theorem upper_linear_budget (P : PlanarPremise) : LinearBudgetStatement := by
  classical
  obtain ⟨C,hC,hP⟩ := P
  obtain ⟨k₀,hk₀,hwin⟩ := dyadic_budget C hC
  intro m hm
  let D₀ := 6+2*(4+k₀)
  let D := m*(4+D₀)+40*(3*D₀+2)
  refine ⟨D,by dsimp [D,D₀]; omega,C+2,by linarith,fun α hα hα' f hf n hn => ?_⟩
  have hn' : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn4 : (1:ℝ) ≤ (n:ℝ)^4 := one_le_pow₀ hn'
  let h := ((n:ℝ)^4)⁻¹
  have hh : 0<h := by dsimp [h]; positivity
  let B := 16*(C+2)
  have hB : 0<B := by dsimp [B]; positivity
  let k := 4*n+k₀
  have hk : 2≤k := by dsimp [k]; omega
  let d := 6+2*k
  let U := (2:ℝ)^(k-2)-2
  have hU : (C+1)*(n:ℝ)^4+10 ≤ U := hwin n hn
  choose p hs he hp using fun i => hP α hα hα' (f i) (hf i) n hn
  have hu (i) : Unary α n seg (p i) := ⟨(hs i).1,hp i⟩
  have pf (i) (t) (ht : t∈seg) : |f i t| ≤ 1 := by
    obtain ⟨d,e,hc,he⟩ := hf i
    exact (he t ht).2.2.1
  have pb (i) (t) (ht : t∈seg) : |p i t| ≤ C+1 := by
    have hz : C/(n:ℝ)^4 ≤ C := div_le_self hC.le hn4
    have ha := abs_add_le (p i t-f i t) (f i t)
    rw [sub_add_cancel] at ha
    linarith [pf i t ht,he i t ht]
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let l : Fin m := ⟨2,by omega⟩
  let y : Fin m := ⟨m-1,by omega⟩
  have hij : i≠j := by simp [i,j]
  have hil : i≠l := by simp [i,l]
  have hjl : j≠l := by simp [j,l]
  have hiy : i≠y := by simp [i,y]; omega
  have hjy : j≠y := by simp [j,y]; omega
  have hly : l≠y := by simp [l,y]; omega
  let S : Set (Fin m) := {i,j,l}
  have hiS : i∈S := by simp [S]
  have hjS : j∈S := by simp [S]
  have hlS : l∈S := by simp [S]
  have hyS : y∉S := by simp [S,Ne.symm hiy,Ne.symm hjy,Ne.symm hly]
  have spare : ∀ q∉({y}:Set (Fin m)), ∃ b∉({y}:Set (Fin m)), b≠q := by
    intro q hq
    by_cases hh : i=q
    · refine ⟨j,by simpa using hjy,?_⟩
      rwa [←hh,ne_comm]
    · exact ⟨i,by simpa using hiy,hh⟩
  let pH := fun a : Fin m => fun t => p a t/h
  have pcover (a) : LineCover (pH a) := lineCover_div (hs a).2 h
  have pcont (a) : ContinuousOn (pH a) seg := (hs a).1.div_const h
  obtain ⟨βi,hβi,βj,hβj,βl,hβl,ω,hω,hω',hst⟩ :=
    stagger (pH i) (pH j) (pH l) (pcover i) (pcover j) (pcover l) (pcont i) (pcont j) (pcont l)
  let β := fun a : Fin m => if a=i then βi else if a=j then βj else βl
  let γ := fun a => β a-1/2
  have hγ (a) : |γ a|≤1/2 := by
    dsimp [γ,β]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [hβi.1,hβi.2,hβj.1,hβj.2,hβl.1,hβl.2]
  let s := fun a : Fin m => fun t => pH a t-γ a
  have Hs (a) (t) (ht : t∈seg) : |s a t|≤U-2 := by
    have hpp : |pH a t|≤(C+1)*(n:ℝ)^4 := by
      simpa [pH,h,div_eq_mul_inv,abs_mul,abs_of_nonneg (show 0≤(n:ℝ)^4 by positivity)] using
        mul_le_mul_of_nonneg_right (pb a t ht) (show 0≤(n:ℝ)^4 by positivity)
    have hab := abs_sub (pH a t) (γ a)
    dsimp only [s]; linarith [hγ a]
  obtain ⟨G,hG,hGstrip⟩ := roundResid_ext hα hα' hω hω' k hk
  obtain ⟨V,hV,hVstrip⟩ := readD_ext hα hα' k hk
  obtain ⟨F,hF,hFstrip⟩ := readPhi_ext hα hα' k hk
  let r := payload B (p y)
  have hr (t) (ht : t∈seg) : 0≤r t ∧ r t≤2/5 := by
    have hpb := abs_le.mp (pb y t ht)
    have htb : 0≤t ∧ t≤1 := ht
    have hd : -(1/16:ℝ) ≤ (p y t-t)/B ∧ (p y t-t)/B ≤ 1/16 := by
      constructor
      · apply (le_div_iff₀ hB).2; dsimp only [B]; linarith
      · apply (div_le_iff₀ hB).2; dsimp only [B]; linarith
    dsimp [r,payload]; constructor <;> linarith [hd.1,hd.2]
  let label := fun a => if a∈S then coarse h (γ a) G (p a) r else p a
  let X := filled y label m
  obtain ⟨hx,hxc⟩ := encoded_trace hα hα' y S spare h B γ p hu G hG
  have Xi (a) (ha : a∈S) (t) : X t a = coded G (r t) (s a t) := by
    simp [X,filled,label,ne_of_mem_of_not_mem ha hyS,ha,coarse,coded,s,pH]
  have Xy (t) : X t y=t := by simp [X,filled]
  have Xe (a) (hsy : a≠y) (ha : a∉S) (t) : X t a=p a t := by
    simp [X,filled,label,hsy,ha]
  have dec (t) (ht : t∈seg) : decode V F (X t i) (X t j) (X t l)=r t := by
    rw [Xi i hiS,Xi j hjS,Xi l hlS]
    apply decode_codes hGstrip hVstrip hFstrip hω hω' (hr t ht).1 (hr t ht).2
      _ _ _ (Hs i t ht) (Hs j t ht) (Hs l t ht)
    simp only [s,γ,grid_shift]
    simpa [β,hij,hjl,Ne.symm hij,Ne.symm hil,Ne.symm hjl] using hst t ht
  let decfun := fun t => B*decode V F (X t i) (X t j) (X t l)
  let Z := plus X y decfun
  have hdec : Tracks α m (40*(d+2*d+2)) seg X Z :=
    decodeNet hα hα' X hxc i j l y hij hil hiy (Ne.symm hjy) (Ne.symm hly) B V F hV hF
  have hZ : ContinuousOn Z seg := by
    apply continuousOn_plus hxc
    have hcv := cont_of_shear hV
    have hcf := cont_of_shear hF
    have Xa (a : Fin m) : ContinuousOn (fun t => X t a) seg := (continuous_apply a).comp_continuousOn hxc
    have hj := hcv.comp_continuousOn (Xa j)
    have hl := hcv.comp_continuousOn (Xa l)
    exact continuousOn_const.mul (((hj.inf hl).add (hcf.comp_continuousOn ((Xa i).sub (hj.inf hl)))).sub
      (hcf.comp_continuousOn ((Xa i).sub (hj.sup hl))))
  let A := diagAff (fun a => if a∈S then h else 1)
    (fun a => if a∈S then h*γ a else if a=y then -B/4 else 0)
  have finalT := tracks_chain (tracks_chain hx hxc hdec) hZ (Tracks.affine Z A (α:=α) (w:=m))
  obtain ⟨net,hw,hd,hnet⟩ := finalT h hh
  refine ⟨net,hw,?_,fun t ht a=>?_⟩
  · have hkn : k ≤ (4+k₀)*n := by
      dsimp [k]; rw [Nat.add_mul]; have := Nat.mul_le_mul_left k₀ hn; omega
    have hdn : d ≤ D₀*n := by
      dsimp [d,D₀]; have h6 := Nat.mul_le_mul_left 6 hn; nlinarith
    have first : m*(4*n+d) ≤ m*((4+D₀)*n) := Nat.mul_le_mul_left m (by nlinarith)
    have h2 := Nat.mul_le_mul_left 2 hn
    have hdecN : d+2*d+2 ≤ (3*D₀+2)*n := by nlinarith
    change net.depth ≤ (m*(4+D₀)+40*(3*D₀+2))*n
    change net.depth ≤ m*(4*n+d)+40*(d+2*d+2)+0 at hd
    calc
      _ ≤ m*((4+D₀)*n)+40*((3*D₀+2)*n) := by omega
      _ = _ := by ring
  · have herr := hnet t ht a
    change |net.eval (vec1 t) a - A (Z t) a|<h at herr
    have hclose : |A (Z t) a-p a t|≤h := by
      by_cases ha : a∈S
      · have hany : a≠y := ne_of_mem_of_not_mem ha hyS
        have ha' : A (Z t) a=h*(coded G (r t) (s a t)+γ a) := by
          simp [A,diagAff,Z,plus,ha,hany,Xi a ha]; ring
        rw [ha']
        exact coded_coarse hGstrip hω hω' (by rw [abs_of_nonneg (hr t ht).1]; exact (hr t ht).2)
          hh _ _ (le_trans (Hs a t ht) (by linarith))
      · by_cases hy : a=y
        · subst a
          have hy' : A (Z t) y=p y t := by
            simp [A,diagAff,Z,plus,hyS,decfun,dec t ht,Xy,r,payload]; field_simp [hB.ne']; ring
          rw [hy',sub_self,abs_zero]; exact hh.le
        · have ha' : A (Z t) a=p a t := by simp [A,diagAff,Z,plus,ha,hy,Xe _ hy ha]
          rw [ha',sub_self,abs_zero]; exact hh.le
    have htri := abs_add_le (net.eval (vec1 t) a-A (Z t) a) (A (Z t) a-p a t)
    have htri' := abs_add_le (net.eval (vec1 t) a-p a t) (p a t-f a t)
    have hresult : |net.eval (vec1 t) a-f a t|≤h+h+C/(n:ℝ)^4 := by
      simp only [sub_add_sub_cancel] at htri htri'
      linarith [he a t ht]
    apply hresult.trans
    apply le_of_eq; dsimp [h]; ring

theorem upper (P : PlanarPremise) : UpperStatement := rate_of_linear_budget (upper_linear_budget P)
end CW4.Upper
