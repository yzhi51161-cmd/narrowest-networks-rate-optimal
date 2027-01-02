import CW4.Basic

/-! A common-knot loader. Each interpolant uses exactly one hinge per interior
knot; the second load uses the same ordinate values, now indexed by address. -/
noncomputable section
namespace CW3.Front

def mix (s a b : ℝ) : ℝ := (1-s)*a+s*b
def pos (s : ℝ) : ℝ := max s 0
def slope (a b : ℕ → ℝ) (i : ℕ) : ℝ := (b (i+1)-b i)/(a (i+1)-a i)
def affinePiece (a b : ℕ → ℝ) (i : ℕ) (s : ℝ) : ℝ := b i+slope a b i*(s-a i)

/-- K interior knots; index 0 and K+1 are the two endpoint nodes. -/
def poly (a b : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => affinePiece a b 0
  | k+1 => fun x => poly a b k x + (slope a b (k+1)-slope a b k)*pos (x-a (k+1))

def Inc (a : ℕ → ℝ) (k : ℕ) : Prop := ∀ i, i ≤ k → a i < a (i+1)

theorem inc_weaken {a k l} (h : Inc a k) (hl : l ≤ k) : Inc a l :=
  fun i hi => h i (hi.trans hl)

theorem inc_le {a k i j} (h : Inc a k) (hi : i ≤ j) (hj : j ≤ k+1) : a i ≤ a j := by
  induction j with
  | zero => obtain rfl := Nat.le_zero.mp hi; rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hi with e|e
    · rw [e]
    · exact (ih (by omega) (by omega)).trans (h j (by omega)).le

theorem piece_right {a b : ℕ → ℝ} {i : ℕ} (h : a i < a (i+1)) :
    affinePiece a b i (a (i+1)) = b (i+1) := by
  unfold affinePiece slope; field_simp [sub_ne_zero.mpr h.ne']; ring

theorem poly_last {a b : ℕ → ℝ} {k : ℕ} (h : Inc a k) {x : ℝ} (hx : a k ≤ x) :
    poly a b k x = affinePiece a b k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [poly]
    rw [ih (inc_weaken h (by omega)) ((h k (by omega)).le.trans hx)]
    unfold pos; rw [max_eq_left (sub_nonneg.mpr hx)]
    have hp := piece_right (b:=b) (h k (by omega))
    unfold affinePiece at hp ⊢
    linear_combination hp

theorem poly_on_cell {a b : ℕ → ℝ} {k i : ℕ} (h : Inc a k) (hi : i ≤ k)
    {x : ℝ} (hx₀ : a i ≤ x) (hx₁ : x ≤ a (i+1)) :
    poly a b k x = affinePiece a b i x := by
  induction k with
  | zero => obtain rfl := Nat.le_zero.mp hi; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with e|e
    · subst i; exact poly_last h hx₀
    · simp only [poly]
      rw [ih (inc_weaken h (by omega)) (by omega)]
      have hx : x ≤ a (k+1) := hx₁.trans (inc_le h (by omega) (by omega))
      simp [pos, max_eq_right (sub_nonpos.mpr hx)]

theorem mix_mem {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    mix s a b ∈ Set.Icc a b := by
  rcases hs with ⟨hl,hu⟩
  unfold mix; constructor <;> nlinarith [mul_nonneg hl (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hab)]

/-- Interpolation parameter is preserved after passing to the address coordinate. -/
theorem poly_mix {a b : ℕ → ℝ} {k i : ℕ} (h : Inc a k) (hi : i ≤ k)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    poly a b k (mix s (a i) (a (i+1))) = mix s (b i) (b (i+1)) := by
  have ha := h i hi
  obtain ⟨hl,hu⟩ := mix_mem ha.le hs
  rw [poly_on_cell h hi hl hu]
  unfold affinePiece slope mix
  field_simp [sub_ne_zero.mpr ha.ne']; ring

theorem mix_of_mem {a b x : ℝ} (h : a < b) (hl : a ≤ x) (hu : x ≤ b) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, x = mix s a b := by
  refine ⟨(x-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (by linarith)⟩, ?_⟩
  unfold mix; field_simp [sub_ne_zero.mpr h.ne']; ring

theorem exists_cell {a : ℕ → ℝ} {k : ℕ} (h : Inc a k) {x : ℝ}
    (hx : x ∈ Set.Icc (a 0) (a (k+1))) :
    ∃ i ≤ k, ∃ s ∈ Set.Icc (0:ℝ) 1, x = mix s (a i) (a (i+1)) := by
  induction k with
  | zero => exact ⟨0, by omega, mix_of_mem (h 0 (by omega)) hx.1 hx.2⟩
  | succ k ih =>
    by_cases hb : x ≤ a (k+1)
    · obtain ⟨i,hi,H⟩ := ih (inc_weaken h (by omega)) ⟨hx.1,hb⟩
      exact ⟨i,by omega,H⟩
    · exact ⟨k+1,le_rfl,mix_of_mem (h (k+1) le_rfl) (le_of_not_ge hb) hx.2⟩

/-- Coefficients for the width-three common-knot sweep, in increasing order. -/
def jumps (a b : ℕ → ℝ) (i : ℕ) := slope a b (i+1) - slope a b i

theorem poly_sum (a b : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    poly a b k x = affinePiece a b 0 x +
      ∑ i ∈ Finset.range k, jumps a b i * pos (x-a (i+1)) := by
  induction k with
  | zero => simp [poly]
  | succ k ih => simp only [poly]; rw [ih, Finset.sum_range_succ]; unfold jumps; ring

end CW3.Front

noncomputable section
namespace CW3.Front
open Set

def alt {α : Type*} (A B : ℕ → α) (i : ℕ) : α :=
  if i % 2 = 0 then A (i/2) else B (i/2)

@[simp] theorem alt_even {α : Type*} (A B : ℕ → α) (j : ℕ) :
    alt A B (2*j) = A j := by
  have h : (2*j)%2=0 := by omega
  simp [alt,h]

@[simp] theorem alt_odd {α : Type*} (A B : ℕ → α) (j : ℕ) :
    alt A B (2*j+1) = B j := by
  have h' : (2*j+1)/2=j := by omega
  simp [alt,h']

/-- Alternating unshifted and reflected fine coordinates. -/
def phase (j : ℕ) (u : ℝ) := if j%2=0 then u else 1-u
def xnode (n : ℕ) (τ : ℝ) : ℕ → ℝ :=
  alt (fun j => (j:ℝ)/n+τ) (fun j => ((j:ℝ)+1)/n-τ)
def znode (b : ℕ → ℝ) (μ : ℝ) : ℕ → ℝ :=
  alt (fun j => b j+μ) (fun j => b (j+1)-μ)
def cnode (b : ℕ → ℝ) (μ : ℝ) (E : ℕ → ℝ → ℝ) : ℕ → ℝ :=
  alt (fun j => E j (b j+μ - phase j 0)) (fun j => E j (b (j+1)-μ - phase j 1))
def scaled (τ x : ℝ) := (1-2*τ)*x+τ

theorem xnode_inc {n : ℕ} (_hn : 0 < n) {τ : ℝ} (ht : 0 < τ) (hgap : 2*τ < 1/(n:ℝ)) (k : ℕ) :
    Inc (xnode n τ) k := by
  intro i _
  let j := i/2
  rcases (show i=2*j ∨ i=2*j+1 by dsimp [j]; omega) with h|h
  · have h₁ : (j:ℝ)/n + τ < ((j:ℝ)+1)/n-τ := by
      rw [add_div]; linarith
    simpa only [h,xnode,alt_even,alt_odd] using h₁
  · rw [h, show 2*j+1+1=2*(j+1) by omega]; simp only [xnode,alt_even,alt_odd,Nat.cast_add,Nat.cast_one]
    linarith

theorem znode_inc {n : ℕ} (hn : 0 < n) {b : ℕ → ℝ} {μ : ℝ} (hm : 0 < μ)
    (hb : ∀ j < n, b j + 2*μ < b (j+1)) : Inc (znode b μ) (2*n-2) := by
  intro i hi
  let j := i/2
  have hj : j<n := by dsimp [j]; omega
  have hgap := hb j hj
  rcases (show i=2*j ∨ i=2*j+1 by dsimp [j]; omega) with h|h
  · simp only [h,znode,alt_even,alt_odd]; linarith
  · rw [h, show 2*j+1+1=2*(j+1) by omega]; simp only [znode,alt_even,alt_odd]
    linarith

theorem scaled_mem {n : ℕ} (hn : 0<n) {τ x : ℝ}
    (hgap : 2*τ < 1/(n:ℝ)) (hx : x ∈ Icc (0:ℝ) 1) :
    scaled τ x ∈ Icc (xnode n τ 0) (xnode n τ (2*n-2+1)) := by
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hnz : (n:ℝ) ≠ 0 := by positivity
  have ht : 2*τ < 1 := hgap.trans_le ((div_le_one (by positivity)).mpr hn')
  have h0 : xnode n τ 0 = τ := by simp [xnode,alt]
  have hh : 2*n-2+1 = 2*(n-1)+1 := by omega
  have hr : xnode n τ (2*n-2+1) = 1-τ := by
    rw [hh]; simp only [xnode,alt_odd,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel,div_self hnz]
  rw [h0,hr]; rcases hx with ⟨hx,hy⟩; unfold scaled
  constructor <;> nlinarith [mul_nonneg (by linarith : 0≤1-2*τ) hx,
    mul_nonneg (by linarith : 0≤1-2*τ) (by linarith : 0≤1-x)]

theorem scaled_error {τ x : ℝ} (ht : 0≤τ) (hx : x ∈ Icc (0:ℝ) 1) :
    |x-scaled τ x| ≤ τ := by
  rcases hx with ⟨hx,hy⟩; unfold scaled; apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg ht hx, mul_nonneg ht (by linarith : 0≤1-x)]

theorem main_sample_error {n j : ℕ} {τ u x : ℝ} (ht : 0≤τ)
    (hx : x ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (he : scaled τ x = mix u (xnode n τ (2*j)) (xnode n τ (2*j+1))) :
    |x-((j:ℝ)+u)/n| ≤ 2*τ := by
  have h' : scaled τ x - ((j:ℝ)+u)/n = (1-2*u)*τ := by
    rw [he]; simp only [xnode,alt_even,alt_odd]; unfold mix; ring
  have A := scaled_error ht hx
  have B : |scaled τ x - ((j:ℝ)+u)/n| ≤ τ := by
    rw [h']; rcases hu with ⟨hl,hr⟩; apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg hl ht,mul_nonneg (sub_nonneg.mpr hr) ht]
  linarith [abs_sub_le x (scaled τ x) (((j:ℝ)+u)/n)]

theorem trans_sample_error {n j : ℕ} {τ u x : ℝ} (ht : 0≤τ)
    (hx : x ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (he : scaled τ x = mix u (xnode n τ (2*j+1)) (xnode n τ (2*(j+1)))) :
    |x-((j:ℝ)+1)/n| ≤ 2*τ := by
  have h' : scaled τ x - ((j:ℝ)+1)/n = (2*u-1)*τ := by
    rw [he]; simp only [xnode,alt_even,alt_odd,Nat.cast_add,Nat.cast_one]; unfold mix; ring
  have A := scaled_error ht hx
  have B : |scaled τ x - ((j:ℝ)+1)/n| ≤ τ := by
    rw [h']; rcases hu with ⟨hl,hr⟩; apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg hl ht,mul_nonneg (sub_nonneg.mpr hr) ht]
  linarith [abs_sub_le x (scaled τ x) (((j:ℝ)+1)/n)]

theorem phase_mem (j : ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    phase j s ∈ Icc (0:ℝ) 1 := by
  rcases hs with ⟨hl,hu⟩
  unfold phase; split <;> constructor <;> linarith

theorem phase_mix (j : ℕ) (s : ℝ) : mix s (phase j 0) (phase j 1) = phase j s := by
  unfold phase mix; split <;> ring

theorem mix_sub (s a b c d : ℝ) : mix s (a-c) (b-d) = mix s a b - mix s c d := by
  unfold mix; ring

/-- Physical address, initial code and reloaded code all run on the *same*
barycentric parameter, including on the switching strips. -/
theorem loader {n : ℕ} (hn : 0<n) {τ μ : ℝ} (ht : 0<τ) (hgap : 2*τ<1/(n:ℝ))
    {b : ℕ → ℝ} (hm : 0<μ) (hb : ∀ j<n, b j+2*μ < b (j+1))
    (E : ℕ → ℝ → ℝ) (hE : ∀ j s v w, E j (mix s v w)=mix s (E j v) (E j w))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    let k := 2*n-2
    let Z := poly (xnode n τ) (znode b μ) k (scaled τ x)
    let z₀ := poly (xnode n τ) (cnode b μ E) k (scaled τ x)
    z₀ = poly (znode b μ) (cnode b μ E) k Z ∧
    ((∃ j<n, ∃ s ∈ Icc (0:ℝ) 1, |x-((j:ℝ)+s)/n| ≤ 2*τ ∧
         Z = mix s (b j+μ) (b (j+1)-μ) ∧ z₀=E j (Z-phase j s)) ∨
     (∃ j, 0<j ∧ j<n ∧ |x-(j:ℝ)/n| ≤ 2*τ ∧ |Z-b j| ≤ μ)) := by
  intro k Z z₀
  have HX := xnode_inc hn ht hgap k
  have HZ := znode_inc hn hm hb
  obtain ⟨i,hi,s,hs,hx'⟩ := exists_cell HX (scaled_mem hn hgap hx)
  have ZA : Z = mix s (znode b μ i) (znode b μ (i+1)) := by
    dsimp [Z]; rw [hx', poly_mix HX hi hs]
  have CA : z₀ = mix s (cnode b μ E i) (cnode b μ E (i+1)) := by
    dsimp [z₀]; rw [hx',poly_mix HX hi hs]
  refine ⟨?_,?_⟩
  · rw [ZA, CA, poly_mix HZ hi hs]
  · let j := i/2
    have H : i=2*j ∨ i=2*j+1 := by dsimp [j]; omega
    dsimp [k] at hi
    rcases H with h|h
    · rw [h] at hx' ZA CA
      left
      refine ⟨j,by omega,s,hs,main_sample_error ht.le hx hs hx',?_,?_⟩
      · simpa [znode] using ZA
      · rw [CA,ZA]; simp only [znode,cnode,alt_even,alt_odd]
        rw [← hE, mix_sub, phase_mix]
    · have ii : i+1=2*(j+1) := by omega
      have xloc := trans_sample_error ht.le hx hs (by simpa only [h,ii] using hx' :
        scaled τ x = mix s (xnode n τ (2*j+1)) (xnode n τ (2*(j+1))))
      right
      refine ⟨j+1,by omega,by omega,?_,?_⟩
      · simpa using xloc
      · rw [ZA,ii,h]; simp only [znode,alt_even,alt_odd]
        have m := mix_mem (a:=b (j+1)-μ) (b:=b (j+1)+μ) (by linarith) hs
        rcases m with ⟨ml,mr⟩; exact abs_le.mpr ⟨by linarith,by linarith⟩

end CW3.Front
