import CW4.FoldUniform
import CW2.ToothBounds
import CW2.PiecewiseAffine

noncomputable section
namespace CW2
open scoped BigOperators

/-- Oriented folds reflect the tooth and reverse its sign on every other
block. The two atom families are exchanged on those blocks. -/
def altSign (j : ℕ) : ℝ := if j%2=0 then 1 else -1
def altOff (a off : ℝ) (j : ℕ) : ℝ := if j%2=0 then off else 4*a-off

def altTeeth (a off r : ℝ) : ℕ → HingeSum
  | 0 => ⟨0,0,[]⟩
  | n+1 => (altTeeth a off r n).plus ((toothSpline (edge a n+altOff a off n) r).scale (altSign n))

@[simp] theorem altTeeth_knots (a off r : ℝ) (m : ℕ) :
    (altTeeth a off r m).knots.length=3*m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [altTeeth,ih,Nat.mul_add]

theorem altSign_abs (j : ℕ) : |altSign j|=1 := by
  unfold altSign; split_ifs <;> norm_num

theorem altOff_bounds {a off lo hi : ℝ} (hlo : lo ≤ off) (hhi : off ≤ hi)
    (hlo' : lo ≤ 4*a-hi) (hhi' : 4*a-lo ≤ hi) (j : ℕ) :
    lo ≤ altOff a off j ∧ altOff a off j ≤ hi := by
  unfold altOff; split_ifs <;> constructor <;> linarith

theorem altTeeth_run {r : ℝ} (hr : 0 < r) (a off : ℝ) (m : ℕ) (x : ℝ) :
    (altTeeth a off r m).run x = ∑ j ∈ Finset.range m,
      altSign j*tooth (edge a j+altOff a off j) r x := by
  induction m with
  | zero => simp [altTeeth,HingeSum.run,hingeTerms]
  | succ m ih =>
    rw [altTeeth,HingeSum.run_plus,HingeSum.run_scale,toothSpline_run hr,ih,Finset.sum_range_succ]

theorem altTeeth_zero_of_all {r : ℝ} (hr : 0 < r) (a off : ℝ) (m : ℕ) (x : ℝ)
    (hz : ∀ i < m,tooth (edge a i+altOff a off i) r x=0) :
    (altTeeth a off r m).run x=0 := by
  rw [altTeeth_run hr]
  apply Finset.sum_eq_zero
  intro i hi; rw [hz i (Finset.mem_range.mp hi),mul_zero]

theorem altTeeth_one_of_others {r : ℝ} (hr : 0 < r) (a off : ℝ) (m j : ℕ) (x : ℝ)
    (hj : j < m) (hz : ∀ i < m,i ≠ j → tooth (edge a i+altOff a off i) r x=0) :
    (altTeeth a off r m).run x = altSign j*tooth (edge a j+altOff a off j) r x := by
  rw [altTeeth_run hr]
  apply Finset.sum_eq_single j
  · intro i hi hij; rw [hz i (Finset.mem_range.mp hi) hij,mul_zero]
  · intro hj'; exact (hj' (Finset.mem_range.mpr hj)).elim

theorem altTeeth_zero_left {a off r x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ho : r ≤ off) (ho' : off+r ≤ 4*a) (m : ℕ) (hx : x ≤ 0) :
    (altTeeth a off r m).run x=0 := by
  apply altTeeth_zero_of_all hr
  intro i hi
  have h := (altOff_bounds (a:=a) (lo:=r) (hi:=4*a-r) ho
    (by linarith : off ≤ 4*a-r) (by linarith) (by linarith) i).1
  have he : 0 ≤ edge a i := by unfold edge; positivity
  apply tooth_left hr; linarith

theorem altTeeth_zero_right {a off r x : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ho : r ≤ off) (ho' : off+r ≤ 4*a) (m : ℕ) (hx : edge a m ≤ x) :
    (altTeeth a off r m).run x=0 := by
  apply altTeeth_zero_of_all hr
  intro i hi
  have h := (altOff_bounds (a:=a) (lo:=r) (hi:=4*a-r) ho
    (by linarith : off ≤ 4*a-r) (by linarith) (by linarith) i).2
  have he := edge_mono ha.le (show i+1 ≤ m by omega)
  rw [edge_succ] at he
  apply tooth_right hr; linarith

theorem altTeeth_guard {a off γ p v : ℝ} (m j : ℕ) (hg : 0 < γ) (hga : γ < a)
    (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : |p-edge a j| ≤ γ/2) (hv : |v| ≤ a/2+γ/4) :
    (altTeeth a off (a-γ) m).run (p+v)=0 := by
  have ha : 0 ≤ a := by linarith
  apply altTeeth_zero_of_all (by linarith : 0 < a-γ)
  intro i hi
  obtain ⟨hio,hio'⟩ := altOff_bounds (a:=a) ho ho' (by linarith) (by linarith) i
  obtain ⟨hp1,hp2⟩ := abs_le.mp hp
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  by_cases h : i < j
  · have he := edge_mono ha (show i+1 ≤ j by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith); linarith
  · have he := edge_mono ha (show j ≤ i by omega)
    apply tooth_left (by linarith); linarith

theorem altTeeth_on_block {a off γ p v : ℝ} (m j : ℕ) (hj : j < m) (hg : 0 < γ) (hga : γ < a)
    (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : edge a j ≤ p) (hp' : p ≤ edge a (j+1)) (hv : |v| ≤ a/2+γ/4) :
    (altTeeth a off (a-γ) m).run (p+v)=
      altSign j*tooth (edge a j+altOff a off j) (a-γ) (p+v) := by
  have ha : 0 ≤ a := by linarith
  apply altTeeth_one_of_others (by linarith : 0 < a-γ) _ _ _ _ _ hj
  intro i hi hne
  obtain ⟨hio,hio'⟩ := altOff_bounds (a:=a) ho ho' (by linarith) (by linarith) i
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  rcases lt_or_gt_of_ne hne with h | h
  · have he := edge_mono ha (show i+1 ≤ j by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith); linarith
  · have he := edge_mono ha (show j+1 ≤ i by omega)
    apply tooth_left (by linarith); linarith

theorem altTeeth_outer_guard {a off γ p v : ℝ} (m : ℕ) (hg : 0 < γ) (hga : γ < a)
    (ho : 3*a/2 ≤ off) (ho' : off ≤ 5*a/2)
    (hp : p ≤ γ/2 ∨ edge a m-γ/2 ≤ p) (hv : |v| ≤ a/2+γ/4) :
    (altTeeth a off (a-γ) m).run (p+v)=0 := by
  have ha : 0 ≤ a := by linarith
  apply altTeeth_zero_of_all (by linarith : 0 < a-γ)
  intro i hi
  obtain ⟨hio,hio'⟩ := altOff_bounds (a:=a) ho ho' (by linarith) (by linarith) i
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  rcases hp with hp | hp
  · have he : 0 ≤ edge a i := by unfold edge; positivity
    apply tooth_left (by linarith); linarith
  · have he := edge_mono ha (show i+1 ≤ m by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith); linarith

theorem altTeeth_on_unshifted {a off r p : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ho : r ≤ off) (ho' : off+r ≤ 4*a) (m j : ℕ) (hj : j < m)
    (hp : edge a j ≤ p) (hp' : p ≤ edge a (j+1)) :
    (altTeeth a off r m).run p=altSign j*tooth (edge a j+altOff a off j) r p := by
  apply altTeeth_one_of_others hr _ _ _ _ _ hj
  intro i hi hne
  obtain ⟨hio,hio'⟩ := altOff_bounds (a:=a) (lo:=r) (hi:=4*a-r) ho
    (by linarith : off ≤ 4*a-r) (by linarith) (by linarith) i
  rcases lt_or_gt_of_ne hne with h | h
  · have he := edge_mono ha.le (show i+1 ≤ j by omega)
    rw [edge_succ] at he
    apply tooth_right hr; linarith
  · have he := edge_mono ha.le (show j+1 ≤ i by omega)
    apply tooth_left hr; linarith

private theorem altTerm_reflect (a off r x : ℝ) (m i : ℕ) (hi : i < m) :
    altSign (m+(m-1-i))*tooth (edge a (m+(m-1-i))+altOff a off (m+(m-1-i))) r x =
    -(altSign i*tooth (edge a i+altOff a off i) r (edge a (m+m)-x)) := by
  have hs : (m+(m-1-i))+i+1=m+m := by omega
  have hc : ((m+(m-1-i):ℕ):ℝ)+(i:ℝ)+1=((m+m:ℕ):ℝ) := by exact_mod_cast hs
  have hcent : edge a (m+(m-1-i))+altOff a off (m+(m-1-i)) +
      (edge a i+altOff a off i)=edge a (m+m) := by
    unfold edge altOff
    by_cases h : i%2=0
    · have h' : (m+(m-1-i))%2 ≠ 0 := by omega
      rw [if_neg h',if_pos h]
      linear_combination 4*a*hc
    · have h' : (m+(m-1-i))%2=0 := by omega
      rw [if_pos h',if_neg h]
      linear_combination 4*a*hc
  have hsign : altSign (m+(m-1-i))= -altSign i := by
    unfold altSign
    by_cases h : i%2=0
    · rw [if_pos h,if_neg (by omega : (m+(m-1-i))%2 ≠ 0)]
    · rw [if_neg h,if_pos (by omega : (m+(m-1-i))%2=0)]; norm_num
  rw [hsign]
  unfold tooth
  rw [show x-(edge a (m+(m-1-i))+altOff a off (m+(m-1-i))) =
    -(edge a (m+m)-x-(edge a i+altOff a off i)) by linarith,abs_neg]
  ring

theorem altTeeth_double {r : ℝ} (hr : 0 < r) (a off : ℝ) (m : ℕ) (x : ℝ) :
    (altTeeth a off r (m+m)).run x=
      (altTeeth a off r m).run x-(altTeeth a off r m).run (edge a (m+m)-x) := by
  rw [altTeeth_run hr,Finset.sum_range_add,altTeeth_run hr,altTeeth_run hr]
  have h := Finset.sum_range_reflect (fun i => altSign (m+i)*
    tooth (edge a (m+i)+altOff a off (m+i)) r x) m
  rw [←h,sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact altTerm_reflect a off r x m i (Finset.mem_range.mp hi)

/-- The compactly supported signed and reflected tooth comb is exactly the
oriented tent iterate of a single tooth. -/
theorem foldN_altTeeth {a off r : ℝ} (ha : 0 < a) (hr : 0 < r) (ho : r ≤ off) (ho' : off+r ≤ 4*a)
    (k : ℕ) (x : ℝ) :
    CW4.foldN (fun u => tooth off r (4*a*u)) k (x/edge a (2^k)) =
      (altTeeth a off r (2^k)).run x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero,CW4.foldN,altTeeth_run hr,Finset.sum_range_one]
    simp [edge,altSign,altOff]
    congr 1
    field_simp
  | succ k ih =>
    let L := edge a (2^k)
    have hL : 0 < L := by dsimp [L,edge]; positivity
    have hd : (2:ℕ)^(k+1)=2^k+2^k := by rw [pow_succ]; omega
    have he : edge a (2^(k+1))=2*L := by rw [hd]; simp [L,edge,Nat.cast_add]; ring
    rw [CW4.foldN,CW4.orient,he,hd,altTeeth_double hr]
    by_cases hx : x ≤ L
    · have hu : x/(2*L) ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
      rw [if_pos hu,CW4.tent,if_pos hu]
      rw [show 2*(x/(2*L))=x/L by field_simp,ih]
      have hz : (altTeeth a off r (2^k)).run (edge a (2^k+2^k)-x)=0 := by
        apply altTeeth_zero_right ha hr ho ho'
        have hh : edge a (2^k+2^k)=2*L := by simp [L,edge,Nat.cast_add]; ring
        rw [hh]; change L ≤ 2*L-x; linarith
      rw [hz,sub_zero]
    · have hu : ¬ x/(2*L) ≤ 1/2 := by
        intro hh; have hh' := (div_le_iff₀ (by positivity : 0 < 2*L)).1 hh; linarith
      rw [if_neg hu,CW4.tent,if_neg hu]
      have hh : edge a (2^k+2^k)=2*L := by simp [L,edge,Nat.cast_add]; ring
      rw [hh,show 2-2*(x/(2*L))=(2*L-x)/L by field_simp <;> ring,ih]
      rw [altTeeth_zero_right ha hr ho ho' (2^k) (le_of_lt (lt_of_not_ge hx)),zero_sub]


end CW2
