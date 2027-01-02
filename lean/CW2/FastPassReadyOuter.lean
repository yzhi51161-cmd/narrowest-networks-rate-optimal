import CW2.FastPassReady
import CW2.OuterGuard

noncomputable section
namespace CW2.Fast
open scoped BigOperators

theorem prepare_pass_outer {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (n m : ℕ) (hm : 0 < m) (a off amp γ tol : ℝ)
    (hg : 0 < γ) (hga : γ < a) (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (htol : 0 < tol) (ds : List Readout.Digit) (marks codes : ℕ→ℝ)
    (sgn : ℕ→ℕ→ℝ)
    (hreg : ∀ i < n, ∀ j < m, Readout.regular ds (codes i+marks j))
    (hsgn : ∀ i < n, ∀ j < m, Readout.slope ds (codes i+marks j)=sgn i j)
    (hpm : ∀ i < n, ∀ j < m, sgn i j=1 ∨ sgn i j= -1) :
    let H := (teeth a off (a-γ) m).scale (2*amp)
    let Mk := marker a (γ/4) marks (m-1)
    let B := 2*|amp| * (m:ℝ)
    ∃ radius θ : ℝ, 0 < radius ∧ 0 < θ ∧
      (∀ q p ε : ℝ, (p≤γ/2 ∨ edge a m-γ/2≤p) →
        readPass Mk H α θ (a/2) ε ds (q,p)=(q,p)) ∧
      (∀ i < n, ∀ q p ε : ℝ,
        |q-codes i| ≤ radius/2 → -γ/2 ≤ p → p ≤ edge a m+γ/2 →
        0 ≤ ε → ε*B ≤ radius/2 →
        ∃ u : ℝ, readPass Mk H α θ (a/2) ε ds (q,p)=(q+ε*u,p) ∧
          |u| ≤ 2*B ∧
          |u-bitPlane a off (a-γ) amp m (sgn i) p| ≤ tol) := by
  dsimp only
  let H := (teeth a off (a-γ) m).scale (2*amp)
  let Mk := marker a (γ/4) marks (m-1)
  let B := 2*|amp| * (m:ℝ)
  let M := edge a m+γ+1
  have ha : 0 < a := lt_trans hg hga
  have hem : 0 ≤ edge a m := by unfold edge; positivity
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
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
    have ht := teeth_bounds a off (by linarith : 0 < a-γ) m p
    simp only [H,HingeSum.run_scale,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),B]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have hgpass (q p ε : ℝ) (j : ℕ) (hp : |p-edge a j| ≤ γ/2) :
      readPass Mk H α θ (a/2) ε ds (q,p)=(q,p) := by
    apply readPass_off hα hα1 hθ Mk H (a/2) ε (a/2+γ/4) ds q p (hglobal _) (by rw [abs_of_nonneg (by linarith)];linarith)
    intro v hv
    simp [H,teeth_guard m j hg hga ho ho' hp hv]
  have hgouter (q p ε : ℝ) (hp : p≤γ/2 ∨ edge a m-γ/2≤p) :
      readPass Mk H α θ (a/2) ε ds (q,p)=(q,p) := by
    apply readPass_off hα hα1 hθ Mk H (a/2) ε (a/2+γ/4) ds q p (hglobal _) (by rw [abs_of_nonneg (by linarith)];linarith)
    intro v hv
    simp [H,teeth_outer_guard m hg hga ho ho' hp hv]
  refine ⟨radius,θ,hr,hθ,hgouter,?_⟩
  intro i hi q p ε hq hp hp' hε hεB
  rcases block_or_guard m ha hg hp hp' with ⟨j,hj,hj'⟩ | ⟨j,hj,hlo,hhi⟩
  · refine ⟨0,by simpa using hgpass q p ε j hj',by rw [abs_zero]; exact mul_nonneg (by norm_num) hB,?_⟩
    rw [bitPlane_guard m j (sgn i) hg hga ho ho' hj']
    simpa using htol.le
  have hpmem : |p| ≤ M := abs_le.mpr ⟨by dsimp [M];linarith,by dsimp [M];linarith⟩
  have hmark : Mk.run p=marks j := by
    apply marker_on ha.le (by positivity) marks (m-1) j (by omega) p <;> linarith
  obtain ⟨hv,hlocal⟩ := hb (i,j) ((mbank i j).mpr ⟨hi,hj⟩) hθ hθr
  let v := FastReadout.linearDisp α (a/2) ds (codes i+marks j) θ
  change |v.2-sgn i j*(a/2)|<tau at hv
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
  let u := H.run (p+v.2)-(H.run (p+a/2)+H.run (p-a/2))/2
  have heq := readPass_on hα hα1 hθ Mk H (a/2) ε ds q p v h1 h2
  refine ⟨u,heq,readPass_increment_bound H B p v.2 (a/2) hH,?_⟩
  have hs := hpm i hi j hj
  have err := readPass_error H p (a/2) (sgn i j) v.2 hs
  have hdiff : (sgn i j/2)*(H.run (p+a/2)-H.run (p-a/2)) =
      bitPlane a off (a-γ) amp m (sgn i) p := by
    rw [bitPlane_on m j (sgn i) hj hg hga ho ho' (by linarith) (by linarith)]
    have h1' : |a/2| ≤ a/2+γ/4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h2' : |-(a/2)| ≤ a/2+γ/4 := by simpa using h1'
    simp only [H,HingeSum.run_scale]
    rw [teeth_on_block m j hj hg hga ho ho' (by linarith) (by linarith) h1',
      show p-a/2=p+ -(a/2) by ring,
      teeth_on_block m j hj hg hga ho ho' (by linarith) (by linarith) h2']
    ring
  rw [hdiff] at err
  refine err.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hv.le hLip
  have ht : slopeBudget H*tau ≤ tol := by
    dsimp [tau]
    field_simp [show slopeBudget H+1≠0 by positivity]
    nlinarith
  exact hmul.trans ht



end CW2.Fast
