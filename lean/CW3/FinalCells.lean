import CW3.FinishBounds
import CW3.FrontPhysical
import CW3.DecodeBounds
import CW3.GapAssembly
import CW3.Pipeline

noncomputable section
namespace CW3.Finish
open Set CW3.Approx

private theorem pulse_scale {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    |(m:ℝ)*Approx.step (n*m)| *(m:ℝ) = 1/(2*(n:ℝ)^2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [abs_of_nonneg (mul_nonneg hm'.le (step_pos (Nat.mul_pos hn hm)).le)]
  unfold Approx.step eta Approx.h
  push_cast
  field_simp

theorem value_error {f : ℝ → ℝ} (hf : CW4.UnitC2 f) {n m : ℕ} (hn : 60 ≤ n) (hm : 30 ≤ m)
    (words : ℕ → List DM.Event) (hop : ∀ j < n, (words j).map Prod.snd = DM.rowOps m)
    (hsig : ∀ j < n, ∀u, DM.signal (Front.phase j u) ((m:ℝ)*Approx.step (n*m)) (words j) =
       row f n m j u-lin u (coarse f n m j) (coarse f n m (j+1)))
    {x : ℝ} (hx : x ∈ CW4.seg) :
    |Pipeline.value n ((m:ℝ)*Approx.step (n*m)) (gain n) (eps n m) (eps n m)
       (coarse f n m) (fun j => DM.pack ((words j).map Prod.fst)) (DM.rowOps m) x - f x| ≤
        eta (n*m)/2 := by
  let bits := fun j => (words j).map Prod.fst
  let K := (DM.rowOps m).length
  let b := coarse f n m
  let μ := eps n m
  let E := eta (n*m)
  let c := (m:ℝ)*Approx.step (n*m)
  let Z := Front.addr f n m x
  let z := Front.code f n m bits x
  let p := Pipeline.phaseRaw (DM.rowOps m) Z z
  let Q := Pipeline.qRaw (DM.rowOps m) c p z
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hE : 0 < E := eta_pos (Nat.mul_pos hn0 hm0)
  have hsmall : E ≤ 1/16 := Front.eta_small (by omega) (by omega)
  have hlen (j) (hj : j < n) : (bits j).length=K := by
    dsimp [bits,K]; rw [←hop j hj]; simp
  obtain ⟨hload,hZ,hz,_,hcases⟩ := Front.physical_input hf (by omega : 46 ≤ n)
    (by omega : 2 ≤ m) bits K hlen hx
  change z = Front.U f n m bits Z at hload
  change Z ∈ Icc (b 0+μ) (b n-μ) at hZ
  change z ∈ Icc (0:ℝ) 1 at hz
  obtain ⟨hμ,_,_,hY⟩ := Front.numeric hf (by omega : 46 ≤ n) (by omega : 2 ≤ m)
  change 0 < μ at hμ
  have hscale : |c| *(m:ℝ)=1/(2*(n:ℝ)^2) := pulse_scale hn0 hm0
  let S := Unfold.run (gain n) b (Q, DecNet.psi p) (n-1)
  have hvalue : Pipeline.value n c (gain n) μ μ b (fun j => DM.pack (bits j))
      (DM.rowOps m) x = S.1-2*S.2/n := by
    change Pipeline.evaluate n c (gain n) b (DM.rowOps m) Z z (Front.U f n m bits Z) = _
    rw [← hload]; rfl
  change |Pipeline.value n c (gain n) μ μ b (fun j => DM.pack (bits j))
      (DM.rowOps m) x-f x| ≤ E/2
  rw [hvalue]
  rcases hcases with ⟨j,hj,u,hu,hxy,hza,hzc,_⟩ | ⟨j,hjp,hj,hxy,hzb⟩
  · let t := Front.phase j u
    change Z=Front.mix u (b j+μ) (b (j+1)-μ) at hza
    change z=DM.pack (bits j) (Z-t) at hzc
    have ht : t ∈ Icc (0:ℝ) 1 := Front.phase_mem j hu
    have hbnd : |Z-t-1/2|+|c|/4*(5*(m-1:ℕ))≤21/8 := by
      have hzy := hY Z hZ t ht
      change |Z-t-1/2| ≤ 5/2+E/4 at hzy
      have hN : (60:ℝ) ≤ n := by exact_mod_cast hn
      have h100 : (100:ℝ) ≤ 2*(n:ℝ)^2 := by
        calc (100:ℝ) ≤ 2*60^2 := by norm_num
             _ ≤ 2*(n:ℝ)^2 := by gcongr
      have hh : |c| *(m:ℝ) ≤ 1/100 := hscale.le.trans (one_div_le_one_div_of_le (by norm_num) h100)
      push_cast [Nat.cast_sub hm0] 
      nlinarith only [hh,hzy,hsmall,abs_nonneg c]
    obtain ⟨hp,hq⟩ := DM.true_decoder (hop j hj) hm0 (c:=c) (Z:=Z) ht hbnd
    rw [←hzc] at hp hq
    change p=t at hp
    change p+DM.amp (DM.scan c p (DM.rowOps m) z) = Z+DM.signal t c (words j) at hq
    change Q = Z+DM.signal t c (words j) at hq
    rw [hsig j hj u] at hq
    change Q = Z + (row f n m j u-lin u (b j) (b (j+1))) at hq
    have hdiff : Q-row f n m j u = (1-2*u)*μ := by
      rw [hq,hza]; unfold Front.mix lin; ring
    have hql : -μ*u ≤ Q-row f n m j u := by rw [hdiff]; nlinarith [mul_nonneg hμ.le (sub_nonneg.mpr hu.2)]
    have hqu : Q-row f n m j u ≤ μ*(1-u) := by rw [hdiff]; nlinarith [mul_nonneg hμ.le hu.1]
    have hrun : S = (Q,(j:ℝ)+u) := by
      dsimp only [S]; rw [hp,Unfold.psi_on ht]
      change Unfold.run (gain n) b (Q,Front.phase j u) (n-1)=_
      rw [← Unfold.phase_front]
      exact good_run hf (by omega) (by omega) hj hu hql hqu
    rw [hrun]
    dsimp only [Prod.fst,Prod.snd]
    let y := ((j:ℝ)+u)/n
    have hy : y ∈ CW4.seg := by
      constructor
      · dsimp [y]; exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hu.1) hn'.le
      · apply (div_le_one hn').mpr
        have hnat : (j:ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n by omega)
        linarith [hu.2]
    apply good hf hx hy hE.le (by rfl) (by rw [abs_sub_comm];exact hxy) (S:=row f n m j u)
    · change |Q-row f n m j u| ≤ μ
      rw [hdiff,abs_mul,abs_of_nonneg hμ.le]
      have hu' : |1-2*u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
      simpa using mul_le_mul_of_nonneg_right hu' hμ.le
    · exact row_approx hf hn0 hm0 hj hu
  · change |Z-b j| ≤ μ at hzb
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjp)
    have hl := (coarse_bound hf (j:=0) hn0 hm0 (by omega)).1
    have hh := (coarse_bound hf (j:=n) hn0 hm0 le_rfl).2
    change -1-E/4 ≤ b 0 at hl
    change b n ≤ 3+E/4 at hh
    have h0 : -11/10 ≤ Z := by linarith [hZ.1]
    have h1 : Z ≤ 31/10 := by linarith [hZ.2]
    have hdec := DM.collar_decoder (by omega : 46 ≤ n) hm0 (Z:=Z) (z:=z) (c:=c)
      (j+1) h0 h1 hz hscale.le
    change 2*(n:ℝ)*|Q-Z| ≤ Unfold.phase (j+1) (DecNet.psi p)/2 at hdec
    have hcenter : |gain n*(Q-b (j+1))| ≤ Unfold.phase (j+1) (DecNet.psi p)/2+gain n*μ := by
      have hg : 0≤gain n := by unfold gain; positivity
      rw [abs_mul,abs_of_nonneg hg]
      have H := (abs_sub_le Q Z (b (j+1))).trans (add_le_add_left hzb _)
      calc gain n*|Q-b (j+1)| ≤ gain n*(|Q-Z|+μ) := mul_le_mul_of_nonneg_left H hg
           _ = gain n*|Q-Z|+gain n*μ := mul_add _ _ _
           _ ≤ _ := add_le_add_right hdec _
    obtain ⟨hQ,hR⟩ := collar_run hf (by omega) (by omega) hj (Unfold.psi_mem p) hcenter
    change |S.1-b (j+1)|≤2*μ at hQ
    change |S.2-((j:ℝ)+1)|≤2*gain n*μ at hR
    have hjmem : ((j:ℝ)+1)/n ∈ CW4.seg := by
      constructor
      · positivity
      · apply (div_le_one hn').mpr
        exact_mod_cast hj.le
    apply bridge hf hx hjmem hn' hE.le (b:=b (j+1))
    · rw [abs_sub_comm]; simpa using hxy
    · exact hQ
    · simpa only [Nat.cast_add,Nat.cast_one] using coarse_approx hf (j:=j+1) hn0 hm0
    · exact hR

end CW3.Finish
