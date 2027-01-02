import CW2.ScanCore
import CW2.Marker
import CW2.ToothBounds
import CW2.Bank

noncomputable section
namespace CW2
open scoped BigOperators

/-- Signed unshrunk (or shrunk) detail of one bit plane. -/
def bitPlane (a off radius amplitude : ℝ) (m : ℕ) (sgn : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, amplitude * sgn j *
    (tooth (edge a j+off) radius (p+a/2)-tooth (edge a j+off) radius (p-a/2))

theorem tooth_nonneg (c r x : ℝ) : 0  ≤  tooth c r x := by
  unfold tooth
  exact le_max_right _ _
theorem tooth_le_one (c : ℝ) {r : ℝ} (hr : 0  <  r) (x : ℝ) : tooth c r x  ≤  1 := by
  unfold tooth
  apply max_le <;> first | linarith [div_nonneg (abs_nonneg (x-c)) hr.le] | norm_num

theorem individual_tooth_guard {a off γ p v : ℝ} (j i : ℕ) (hg : 0  <  γ)
    (hga : γ  <  a) (ho : 3*a/2  ≤  off) (ho' : off  ≤  5*a/2)
    (hp : |p-edge a j|  ≤  γ/2) (hv : |v|  ≤  a/2+γ/4) :
    tooth (edge a i+off) (a-γ) (p+v) = 0 := by
  obtain ⟨hp1,hp2⟩ := abs_le.mp hp
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  by_cases h : i  <  j
  · have he := edge_mono (by linarith : 0  ≤  a) (show i+1 ≤ j by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith)
    linarith
  · have he := edge_mono (by linarith : 0 ≤ a) (show j ≤ i by omega)
    apply tooth_left (by linarith)
    linarith

theorem individual_tooth_other {a off γ p v : ℝ} (j i : ℕ) (hne : i ≠ j)
    (hg : 0  <  γ) (hga : γ  <  a)
    (ho : 3*a/2  ≤  off) (ho' : off  ≤  5*a/2)
    (hp : edge a j  ≤  p) (hp' : p  ≤  edge a (j+1)) (hv : |v|  ≤  a/2+γ/4) :
    tooth (edge a i+off) (a-γ) (p+v) = 0 := by
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  rcases lt_or_gt_of_ne hne with h | h
  · have he := edge_mono (by linarith : 0  ≤  a) (show i+1 ≤ j by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith)
    linarith
  · have he := edge_mono (by linarith : 0  ≤  a) (show j+1 ≤ i by omega)
    apply tooth_left (by linarith)
    linarith

theorem bitPlane_guard {a off γ amplitude p : ℝ} (m j : ℕ) (sgn : ℕ→ℝ)
    (hg : 0 < γ) (hga : γ < a) (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : |p-edge a j| ≤ γ/2) :
    bitPlane a off (a-γ) amplitude m sgn p = 0 := by
  have h1 : |a/2| ≤ a/2+γ/4 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : |-(a/2)| ≤ a/2+γ/4 := by simpa using h1
  unfold bitPlane
  apply Finset.sum_eq_zero
  intro i hi
  rw [individual_tooth_guard j i hg hga ho ho' hp h1,
    show p-a/2 = p+ -(a/2) by ring,
    individual_tooth_guard j i hg hga ho ho' hp h2]
  ring

theorem bitPlane_on {a off γ amplitude p : ℝ} (m j : ℕ) (sgn : ℕ→ℝ) (hj : j < m)
    (hg : 0 < γ) (hga : γ < a) (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : edge a j ≤ p) (hp' : p ≤ edge a (j+1)) :
    bitPlane a off (a-γ) amplitude m sgn p =
      amplitude*sgn j*(tooth (edge a j+off) (a-γ) (p+a/2)
                        -tooth (edge a j+off) (a-γ) (p-a/2)) := by
  have h1 : |a/2| ≤ a/2+γ/4 := by rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : |-(a/2)| ≤ a/2+γ/4 := by simpa using h1
  unfold bitPlane
  apply Finset.sum_eq_single j
  · intro i hi hne
    rw [individual_tooth_other j i hne hg hga ho ho' hp hp' h1,
      show p-a/2 = p+ -(a/2) by ring,
      individual_tooth_other j i hne hg hga ho ho' hp hp' h2]
    ring
  · simp [hj]

theorem bitPlane_shrink {a γ : ℝ} (off amp : ℝ) (m : ℕ) (sgn : ℕ→ℝ)
    (hg : 0 < γ) (hga : γ < a) (hs : ∀ j < m, |sgn j| ≤ 1) (p : ℝ) :
    |bitPlane a off (a-γ) amp m sgn p - bitPlane a off a amp m sgn p|  ≤ 
      (m:ℝ)*(2*|amp| * (γ/a)) := by
  unfold bitPlane
  rw [←Finset.sum_sub_distrib]
  calc
    _  ≤  ∑ j ∈ Finset.range m, |amp * sgn j *
      (tooth (edge a j+off) (a-γ) (p+a/2)-tooth (edge a j+off) (a-γ) (p-a/2)) -
      amp * sgn j *
      (tooth (edge a j+off) a (p+a/2)-tooth (edge a j+off) a (p-a/2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑ _j ∈ Finset.range m, 2*|amp| * (γ/a) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hL := tooth_shrink hg hga (edge a j+off) (p+a/2)
      have hR := tooth_shrink hg hga (edge a j+off) (p-a/2)
      rw [show amp*sgn j*(tooth (edge a j+off) (a-γ) (p+a/2)-tooth (edge a j+off) (a-γ) (p-a/2)) -
        amp*sgn j*(tooth (edge a j+off) a (p+a/2)-tooth (edge a j+off) a (p-a/2)) =
        amp*sgn j*((tooth (edge a j+off) (a-γ) (p+a/2)-tooth (edge a j+off) a (p+a/2))-
        (tooth (edge a j+off) (a-γ) (p-a/2)-tooth (edge a j+off) a (p-a/2))) by ring,
        abs_mul,abs_mul]
      have ht := (abs_sub _ _).trans (add_le_add hL hR)
      calc
        _  ≤  |amp| * 1*(γ/a+γ/a) := by gcongr; exact hs j hj'
        _ = _ := by ring
    _ = _ := by simp

/-- All phases in a slightly enlarged row are either in a zero guard or in
the interior of exactly one of its contiguous blocks. -/
theorem block_or_guard {a γ p : ℝ} (m : ℕ) (ha : 0 < a) (hg : 0 < γ)
    (hp : -γ/2 ≤ p) (hp' : p ≤ edge a m+γ/2) :
    (∃ j ≤ m, |p-edge a j| ≤ γ/2) ∨
      ∃ j < m, edge a j+γ/2 ≤ p ∧ p ≤ edge a (j+1)-γ/2 := by
  induction m with
  | zero =>
    left
    exact ⟨0,le_rfl,by simp [edge]; exact abs_le.mpr ⟨by linarith,by simpa [edge] using hp'⟩⟩
  | succ m ih =>
    by_cases h : p ≤ edge a m+γ/2
    · rcases ih h with ⟨j,hj,hj'⟩ | ⟨j,hj,hj'⟩
      · exact Or.inl ⟨j,by omega,hj'⟩
      · exact Or.inr ⟨j,by omega,hj'⟩
    · by_cases h' : p ≤ edge a (m+1)-γ/2
      · exact Or.inr ⟨m,by omega,by linarith,h'⟩
      · exact Or.inl ⟨m+1,le_rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩


/-- A prepared pass, with a row-independent reader word. The only hypotheses
are the strict itineraries and their signs at a finite list of marked codes;
the codebook lemma constructs them from the packed digit table. -/
theorem prepare_pass (n m : ℕ) (hm : 0 < m) (a off amp γ tol : ℝ)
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
      (∀ q p ε : ℝ, ∀ j ≤ m, |p-edge a j| ≤ γ/2 →
        readPass Mk H θ (a/2) ε ds (q,p)=(q,p)) ∧
      (∀ i < n, ∀ q p ε : ℝ,
        |q-codes i| ≤ radius/2 → -γ/2 ≤ p → p ≤ edge a m+γ/2 →
        0 ≤ ε → ε*B ≤ radius/2 →
        ∃ u : ℝ, readPass Mk H θ (a/2) ε ds (q,p)=(q+ε*u,p) ∧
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
  obtain ⟨radius,hr,_,hb⟩ := Readout.bank_ready bank (fun _ => ds)
    (fun x => codes x.1+marks x.2) (fun x => sgn x.1 x.2) (fun _ => a/2)
    M tau hM htau
      (fun x hx => hreg x.1 ((mbank _ _).mp hx).1 x.2 ((mbank _ _).mp hx).2)
      (fun x hx => hsgn x.1 ((mbank _ _).mp hx).1 x.2 ((mbank _ _).mp hx).2)
  obtain ⟨r',hr',hf⟩ := Readout.fold_ready ds (a/2) (γ/4) (by positivity)
  let θ := min radius r'/2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθr : θ ≤ radius := by dsimp [θ]; linarith [min_le_left radius r']
  have hθr' : θ ≤ r' := by dsimp [θ]; linarith [min_le_right radius r']
  have hglobal (z : Point) : |(Readout.disp θ (a/2) ds 1 z).2| ≤ a/2+γ/4 := by
    have t := (hf hθ hθr' zero_lt_one z).le
    simpa [abs_of_nonneg (by linarith : 0 ≤ a/2)] using t
  have hH (p : ℝ) : |H.run p| ≤ B := by
    have ht := teeth_bounds a off (by linarith : 0 < a-γ) m p
    simp only [H,HingeSum.run_scale,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),B]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have hgpass (q p ε : ℝ) (j : ℕ) (hp : |p-edge a j| ≤ γ/2) :
      readPass Mk H θ (a/2) ε ds (q,p)=(q,p) := by
    apply readPass_off hθ Mk H (a/2) ε (a/2+γ/4) ds q p (hglobal _) (by rw [abs_of_nonneg (by linarith)];linarith)
    intro v hv
    simp [H,teeth_guard m j hg hga ho ho' hp hv]
  refine ⟨radius,θ,hr,hθ,fun q p ε j hj hp => hgpass q p ε j hp,?_⟩
  intro i hi q p ε hq hp hp' hε hεB
  rcases block_or_guard m ha hg hp hp' with ⟨j,hj,hj'⟩ | ⟨j,hj,hlo,hhi⟩
  · refine ⟨0,by simpa using hgpass q p ε j hj',by rw [abs_zero]; exact mul_nonneg (by norm_num) hB,?_⟩
    rw [bitPlane_guard m j (sgn i) hg hga ho ho' hj']
    simpa using htol.le
  have hpmem : |p| ≤ M := abs_le.mpr ⟨by dsimp [M];linarith,by dsimp [M];linarith⟩
  have hmark : Mk.run p=marks j := by
    apply marker_on ha.le (by positivity) marks (m-1) j (by omega) p <;> linarith
  obtain ⟨hv,hlocal⟩ := hb (i,j) ((mbank i j).mpr ⟨hi,hj⟩) hθ hθr
  let v := Readout.linearDisp (a/2) ds (codes i+marks j) θ
  change |v.2-sgn i j*(a/2)|<tau at hv
  have h1 : Readout.disp θ (a/2) ds 1 (q+Mk.run p,p)=v := by
    apply hlocal zero_lt_one le_rfl
    · dsimp; rw [hmark,show q+marks j-(codes i+marks j)=q-codes i by ring]; linarith
    · exact hpmem
  have h2 : Readout.disp θ (a/2) ds 1 (q+Mk.run p+ε*H.run (p+v.2),p)=v := by
    apply hlocal zero_lt_one le_rfl
    · dsimp
      rw [hmark,show q+marks j+ε*H.run (p+v.2)-(codes i+marks j)=(q-codes i)+ε*H.run (p+v.2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hε]
      have hx := mul_le_mul_of_nonneg_left (hH (p+v.2)) hε
      linarith
    · exact hpmem
  let u := H.run (p+v.2)-(H.run (p+a/2)+H.run (p-a/2))/2
  have heq := readPass_on hθ Mk H (a/2) ε ds q p v h1 h2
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

end CW2
