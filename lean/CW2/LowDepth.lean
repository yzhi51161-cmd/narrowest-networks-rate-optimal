import CW2.Polyline
import CW2.PhysicalRows
import CW2.Scalar

noncomputable section
namespace CW2.LowDepth
open Set CW2.Dyadic

def steps (h : ℝ) (v : ℕ → ℝ) : ℕ → ℕ → List Segment
  | _,0 => []
  | i,n+1 => (h,v (i+1)-v i)::steps h v (i+1) n

@[simp] theorem steps_length (h : ℝ) (v : ℕ → ℝ) (i n : ℕ) :
    (steps h v i n).length = n := by induction n generalizing i <;> simp [steps, *]

theorem steps_pos {h : ℝ} (hh : 0<h) (v : ℕ → ℝ) (i n : ℕ) :
    ∀ z ∈ steps h v i n, 0 < z.1 := by
  induction n generalizing i with
  | zero => simp [steps]
  | succ n ih =>
    intro z hz
    rcases List.mem_cons.mp hz with hz|hz
    · simpa [hz] using hh
    · exact ih _ _ hz

@[simp] theorem widths_steps (h : ℝ) (v : ℕ → ℝ) (i n : ℕ) :
    widths (steps h v i n) = n*h := by
  induction n generalizing i with
  | zero => simp [steps,widths]
  | succ n ih => simp [steps,widths,ih]; ring

@[simp] theorem rises_steps (h : ℝ) (v : ℕ → ℝ) (i n : ℕ) :
    rises (steps h v i n) = v (i+n) - v i := by
  induction n generalizing i with
  | zero => simp [steps,rises]
  | succ n ih =>
    have e : i+1+n=i+(n+1) := by omega
    simp [steps,rises,ih,e]
    <;> ring

theorem steps_split (h : ℝ) (v : ℕ → ℝ) (i k l : ℕ) :
    steps h v i (k+l) = steps h v i k ++ steps h v (i+k) l := by
  induction k generalizing i with
  | zero => simp [steps]
  | succ k ih =>
    simp only [Nat.succ_add,steps,List.cons_append]
    rw [ih]
    rw [show i+1+k=i+(k+1) by omega]

theorem grid_cover (m : ℕ) (hm : 0<m) {z : ℝ} (h₀ : 0≤z) (h₁ : z≤m) :
    ∃ i : ℕ, i<m ∧ (i:ℝ)≤z ∧ z≤(i:ℝ)+1 := by
  exact Physical.cover m hm h₀ h₁

def uniformWord (f : ℝ → ℝ) (m : ℕ) : HingeSum :=
  polyline 0 (f 0) (steps (1/(m:ℝ)) (fun i => f ((i:ℝ)/m)) 0 m)

@[simp] theorem uniformWord_length (f : ℝ → ℝ) (m : ℕ) :
    (uniformWord f m).knots.length = m+1 := by simp [uniformWord]

theorem uniformWord_error {f : ℝ → ℝ} (hf : InBall f) (m : ℕ) (hm : 0<m)
    {x : ℝ} (hx : x ∈ interval) :
    |(uniformWord f m).run x - f x| ≤ 1 / (8*(m:ℝ)^2) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨i,hi,hlo,hhi⟩ := grid_cover m hm (z := (m:ℝ)*x)
    (mul_nonneg hm'.le hx.1) (by nlinarith [mul_nonneg hm'.le (sub_nonneg.mpr hx.2)])
  let v (k:ℕ) : ℝ := f ((k:ℝ)/m)
  let t : ℝ := m*x-i
  have ht : 0≤t := by dsimp [t]; linarith
  have ht' : t≤1 := by dsimp [t]; linarith
  have hsplit : steps (1/(m:ℝ)) v 0 m =
      steps (1/(m:ℝ)) v 0 i ++ (1/(m:ℝ),v (i+1)-v i)::steps (1/(m:ℝ)) v (i+1) (m-i-1) := by
    have he : m = i+((m-i-1)+1) := by omega
    conv_lhs => arg 4; rw [he]
    rw [steps_split]; simp [steps]
  have hleft : (i:ℝ)/m ≤ x := (div_le_iff₀ hm').mpr (by linarith)
  have hright : x ≤ ((i:ℝ)+1)/m := (le_div_iff₀ hm').mpr (by linarith)
  have hsum := polyline_on 0 (f 0) x (steps (1/(m:ℝ)) v 0 i)
    (1/(m:ℝ),v (i+1)-v i) (steps (1/(m:ℝ)) v (i+1) (m-i-1))
    (hsplit ▸ steps_pos (by positivity) v 0 m)
    (by simpa [div_eq_mul_inv] using hleft)
    (by simpa [add_div,div_eq_mul_inv,add_mul] using hright)
  have hmcell : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have ha : (i:ℝ)/m ∈ interval := ⟨by positivity, (div_le_one hm').mpr (by linarith)⟩
  have hb : ((i:ℝ)+1)/m ∈ interval := ⟨by positivity, (div_le_one hm').mpr hmcell⟩
  obtain ⟨hc,hd,hc',hd',hbnd⟩ := inBall_calculus hf
  have hc₀ := chord_sharp hc hd hc' hd' hbnd ha hb ht ht'
  have he : (1-t)*((i:ℝ)/m)+t*(((i:ℝ)+1)/m)=x := by dsimp [t]; field_simp; ring
  have hs : ((((i:ℝ)+1)/m-(i:ℝ)/m )^2/8) = 1/(8*(m:ℝ)^2) := by field_simp; ring
  rw [he,hs] at hc₀
  convert hc₀ using 2
  congr 1
  change (polyline 0 (f 0) (steps _ v 0 m)).run x = _
  rw [hsplit,hsum]
  simp only [rises_steps,widths_steps,Nat.zero_add,v,Nat.cast_add,Nat.cast_one,
    Nat.cast_zero,zero_div,zero_add,Prod.fst,Prod.snd,t]
  field_simp
  <;> ring

/-- Exact shear for small positive depth: no approximation or model restriction. -/
theorem small_depth {f : ℝ → ℝ} (hf : InBall f) (L : ℕ) (hL : 0<L) (hsmall : L<25000) :
    ∃ p : HingeSum, (∀ x ∈ interval, |p.run x-f x| ≤ (862244669:ℝ) / (L:ℝ)^4) ∧
      ∀ α : ℝ, 0<α → α<1 → Compiles α L (shearY p.run) := by
  have hLp : (0:ℝ) < L := by exact_mod_cast hL
  by_cases hw : 4≤L
  · let m := L/2-1
    have hm : 0<m := by dsimp [m]; omega
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hd : 2*(m+1) ≤ L := by dsimp [m]; omega
    have hrough : (L:ℝ) ≤ 5*m := by exact_mod_cast (show L≤5*m by dsimp [m]; omega)
    have hlc : (L:ℝ) ≤ 25000 := by exact_mod_cast (show L≤25000 by omega)
    refine ⟨uniformWord f m,?_,?_⟩
    · intro x hx
      apply (uniformWord_error hf m hm hx).trans
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      by_cases hbig : 9≤L
      · have hratio : (L:ℝ)≤3*m := by exact_mod_cast (show L≤3*m by dsimp [m]; omega)
        have hsq : (L:ℝ)^2 ≤ (3*(m:ℝ))^2 := by gcongr
        have hsL : (L:ℝ)^2 ≤ (25000:ℝ)^2 := by gcongr
        have hprod := mul_le_mul hsq hsL (sq_nonneg _) (sq_nonneg _)
        nlinarith [sq_nonneg (m:ℝ)]
      · have hL8 : (L:ℝ)≤8 := by exact_mod_cast (show L≤8 by omega)
        have hm1 : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
        have hpow : (L:ℝ)^4≤(8:ℝ)^4 := by gcongr
        have hm2 : (1:ℝ)^2≤(m:ℝ)^2 := by gcongr
        nlinarith
    · intro α hα hα'
      obtain hc := compiles_shearY hα hα' (uniformWord f m)
      intro K hK
      obtain ⟨N,hN,e⟩ := hc K hK
      exact ⟨N,hN.trans (by simpa using hd), e⟩
  · let z : HingeSum := ⟨0,0,[]⟩
    refine ⟨z,?_,?_⟩
    · intro x hx
      have hB := (hf.2 x hx).1
      have h₃ : (L:ℝ) ≤ 3 := by exact_mod_cast (show L≤3 by omega)
      have hpow : (L:ℝ)^4 ≤ (3:ℝ)^4 := by gcongr
      have hC : (1:ℝ) ≤ (862244669)/(L:ℝ)^4 :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      simpa [z,HingeSum.run,hingeTerms] using hB.trans hC
    · intro α hα hα' K hK
      obtain ⟨N,hd,e⟩ := compiles_shearY hα hα' z K hK
      exact ⟨N,hd.trans (by simp [z]),e⟩
end CW2.LowDepth
