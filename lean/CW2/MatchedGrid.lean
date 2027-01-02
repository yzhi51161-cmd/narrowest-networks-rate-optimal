import CW2.BendTrace
import CW2.CenteredIncrement

noncomputable section
namespace CW2.Matched

/-- A finite ordered partition, with N internal bend vertices and N+1 cells. -/
structure Grid (N : ℕ) where
  v : ℕ → ℝ
  zero : v 0 = 0
  step : ∀ i ≤ N, v i < v (i+1)

def Grid.domain {N : ℕ} (g : Grid N) : Set ℝ := Set.Icc 0 (g.v (N+1))

theorem Grid.mono {N : ℕ} (g : Grid N) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N+1) :
    g.v i ≤ g.v j := by
  induction j with
  | zero => have hi : i=0 := by omega
            subst i; exact le_rfl
  | succ j ih =>
    by_cases hi : i=j+1
    · subst i; exact le_rfl
    · exact (ih (by omega) (by omega)).trans (g.step j (by omega)).le

theorem Grid.strict {N : ℕ} (g : Grid N) {i j : ℕ} (hij : i<j) (hj : j≤N+1) :
    g.v i < g.v j :=
  (g.step i (by omega)).trans_le (g.mono (by omega) hj)

theorem Grid.vertex_mem {N : ℕ} (g : Grid N) {i : ℕ} (hi : i≤N+1) :
    g.v i∈g.domain := by
  refine ⟨?_,g.mono hi le_rfl⟩
  rw [←g.zero]; exact g.mono (Nat.zero_le i) hi

def mix (t x y : ℝ) : ℝ := (1-t)*x+t*y

def mixPoint (t : ℝ) (x y : Point) : Point := (mix t x.1 y.1,mix t x.2 y.2)

theorem mix_mem {t l r : ℝ} (ht : 0≤t) (ht' : t≤1) (hlr : l≤r) :
    mix t l r∈Set.Icc l r := by
  dsimp [mix]
  exact ⟨by nlinarith [mul_nonneg ht (sub_nonneg.mpr hlr)],
    by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hlr)]⟩

theorem Grid.cell_mem {N : ℕ} (g : Grid N) {i : ℕ} (hi : i≤N) {X : ℝ}
    (hX : X∈Set.Icc (g.v i) (g.v (i+1))) : X∈g.domain := by
  exact ⟨(g.vertex_mem (show i≤N+1 by omega)).1.trans hX.1,
    hX.2.trans (g.vertex_mem (show i+1≤N+1 by omega)).2⟩

theorem interval_cover (v : ℕ→ℝ) (n : ℕ) (X : ℝ) (h0 : v 0≤X) (h1 : X≤v (n+1)) :
    ∃ i≤n, X∈Set.Icc (v i) (v (i+1)) := by
  induction n with
  | zero => exact ⟨0,le_rfl,h0,h1⟩
  | succ n ih =>
    by_cases h : X≤v (n+1)
    · obtain ⟨i,hi,hx⟩ := ih h
      exact ⟨i,by omega,hx⟩
    · exact ⟨n+1,le_rfl,(le_of_not_ge h),h1⟩

theorem Grid.cover {N : ℕ} (g : Grid N) {X : ℝ} (hx : X∈g.domain) :
    ∃ i≤N, ∃ t∈Set.Icc (0:ℝ) 1, X=mix t (g.v i) (g.v (i+1)) := by
  obtain ⟨i,hi,hxi⟩ := interval_cover g.v N X (by rw [g.zero]; exact hx.1) hx.2
  let t := (X-g.v i)/(g.v (i+1)-g.v i)
  have hd := sub_pos.mpr (g.step i hi)
  have ht : t∈Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hxi.1) hd.le,
      (div_le_one hd).2 (by linarith [hxi.2])⟩
  refine ⟨i,hi,t,ht,?_⟩
  have hh : t*(g.v (i+1)-g.v i)=X-g.v i := div_mul_cancel₀ _ hd.ne'
  dsimp [mix]; nlinarith only [hh]

/-- Piecewise affine on the fixed, closed cells, including all endpoints. -/
def OnCells {N : ℕ} (g : Grid N) (f : ℝ→Point) : Prop :=
  ∀ i≤N, ∀ t∈Set.Icc (0:ℝ) 1,
    f (mix t (g.v i) (g.v (i+1)))=mixPoint t (f (g.v i)) (f (g.v (i+1)))

def ScalarOnCells {N : ℕ} (g : Grid N) (f : ℝ→ℝ) : Prop :=
  ∀ i≤N, ∀ t∈Set.Icc (0:ℝ) 1,
    f (mix t (g.v i) (g.v (i+1)))=mix t (f (g.v i)) (f (g.v (i+1)))

theorem mix_affine (A : Affine) (t : ℝ) (x y : Point) :
    A.run (mixPoint t x y)=mixPoint t (A.run x) (A.run y) := by
  apply Prod.ext <;> dsimp [Affine.run,mixPoint,mix] <;> ring

theorem OnCells.affine {N : ℕ} {g : Grid N} {f : ℝ→Point} (hf : OnCells g f) (A : Affine) :
    OnCells g (fun X => A.run (f X)) := by
  intro i hi t ht
  dsimp only
  rw [hf i hi t ht,mix_affine]

theorem normal_mix (β : ℝ) (c v w : Point) (t : ℝ) (x y : Point) :
    normal β v w (pSub (mixPoint t x y) c)=
      mix t (normal β v w (pSub x c)) (normal β v w (pSub y c)) := by
  dsimp [normal,det2,pScale,pSub,mixPoint,mix]
  ring

theorem OnCells.normal {N : ℕ} {g : Grid N} {f : ℝ→Point} (hf : OnCells g f)
    (β : ℝ) (c v w : Point) :
    ScalarOnCells g (fun X => normal β v w (pSub (f X) c)) := by
  intro i hi t ht
  dsimp only
  rw [hf i hi t ht,normal_mix]

def graph (G : ℝ→ℝ) (ε X : ℝ) : Point := (X,ε*G X)

theorem graph_zero (G : ℝ→ℝ) (X : ℝ) : graph G 0 X=(X,0) := by simp [graph]

theorem graph_cells {N : ℕ} (g : Grid N) (G : ℝ→ℝ) (s b : ℕ→ℝ)
    (hG : ∀ i≤N, ∀ X∈Set.Icc (g.v i) (g.v (i+1)), G X=s i*X+b i)
    (ε : ℝ) : OnCells g (graph G ε) := by
  intro i hi t ht
  have hle := (g.step i hi).le
  have hm := mix_mem ht.1 ht.2 hle
  apply Prod.ext
  · rfl
  · dsimp [graph,mixPoint]
    rw [hG i hi _ hm,hG i hi _ ⟨le_rfl,hle⟩,hG i hi _ ⟨hle,le_rfl⟩]
    dsimp [mix]; ring

/-- A fixed cut is a vertex, so either closed cell lies wholly before it
or wholly after it. -/
theorem Grid.cell_side {N : ℕ} (g : Grid N) {i k : ℕ} (hi : i≤N) (hk : k≤N+1) :
    g.v (i+1)≤g.v k ∨ g.v k≤g.v i := by
  by_cases h : i<k
  · left; exact g.mono (by omega) hk
  · right; exact g.mono (by omega) (by omega)

theorem relative_sign_nonneg {a b d : ℝ} (hd : d≤1/2) (ha : 0≤a)
    (h : |b-a|≤d*|a|) : 0≤b := by
  rw [abs_of_nonneg ha] at h
  have h1 := (abs_le.mp h).1
  nlinarith [mul_le_mul_of_nonneg_right hd ha]

theorem relative_sign_nonpos {a b d : ℝ} (hd : d≤1/2) (ha : a≤0)
    (h : |b-a|≤d*|a|) : b≤0 := by
  rw [abs_of_nonpos ha] at h
  have h1 := (abs_le.mp h).2
  nlinarith [mul_le_mul_of_nonneg_right hd (neg_nonneg.mpr ha)]

/-- Relative convergence at the finitely many vertices, including the exact
common zero, extends on the whole grid, without any away-from-cut margin. -/
theorem relative_grid {N : ℕ} (g : Grid N) (k : ℕ) (hk : k≤N+1)
    (a : ℝ→ℝ) (p : ℝ→ℝ→ℝ) (R : ℝ) (hR : 0<R)
    (ha : ScalarOnCells g a)
    (hp : ∀ ε, |ε|<R → ScalarOnCells g (p ε))
    (hcont : ∀ X, ContinuousAt (fun ε => p ε X) 0)
    (hzero : ∀ X, p 0 X=a X)
    (hcut : a (g.v k)=0 ∧ ∀ ε, |ε|<R → p ε (g.v k)=0)
    (hneg : ∀ X∈g.domain, X<g.v k → a X<0)
    (hpos : ∀ X∈g.domain, g.v k<X → 0<a X)
    (d : ℝ) (hd : 0<d) :
    ∃ r : ℝ, 0<r ∧ r≤R ∧ ∀ ε, |ε|<r → ∀ X∈g.domain, |p ε X-a X|≤d*|a X| := by
  classical
  obtain ⟨r,hr,hrR,hvert⟩ := Stability.finite_relative_vertices (Finset.range (N+2))
    (fun i => a (g.v i)) (fun ε i => p ε (g.v i))
    (fun i _ => hcont _) (fun i _ => hzero _) R hR (by
      intro i hi hz ε hε
      have hm := g.vertex_mem (show i≤N+1 by simp at hi; omega)
      rcases lt_trichotomy (g.v i) (g.v k) with h|h|h
      · exact False.elim ((hneg _ hm h).ne hz)
      · change p ε (g.v i)=0
        rw [h]; exact hcut.2 ε hε
      · exact False.elim ((hpos _ hm h).ne' hz)) d hd
  refine ⟨r,hr,hrR,?_⟩
  intro ε hε X hx
  obtain ⟨i,hi,t,ht,rfl⟩ := g.cover hx
  rw [ha i hi t ht,hp ε (hε.trans_le hrR) i hi t ht]
  unfold mix
  apply Stability.relative_interp hd.le ht.1 ht.2
  · exact hvert ε hε i (Finset.mem_range.mpr (by omega))
  · exact hvert ε hε (i+1) (Finset.mem_range.mpr (by omega))
  · have weakneg (X : ℝ) (hX : X∈g.domain) (hXk : X≤g.v k) : a X≤0 := by
      rcases hXk.lt_or_eq with h|h
      · exact (hneg X hX h).le
      · rw [h,hcut.1]
    have weakpos (X : ℝ) (hX : X∈g.domain) (hXk : g.v k≤X) : 0≤a X := by
      rcases hXk.lt_or_eq with h|h
      · exact (hpos X hX h).le
      · rw [←h,hcut.1]
    rcases g.cell_side hi hk with h|h
    · right
      exact ⟨weakneg _ (g.vertex_mem (by omega)) ((g.step i hi).le.trans h),
        weakneg _ (g.vertex_mem (by omega)) h⟩
    · left
      exact ⟨weakpos _ (g.vertex_mem (by omega)) h,
        weakpos _ (g.vertex_mem (by omega)) (h.trans (g.step i hi).le)⟩

/-- Applying one corner with aligned branch signs preserves the fixed grid.
The past branch is identity, the future branch affine. -/
theorem OnCells.corner {N : ℕ} {g : Grid N} {f : ℝ→Point}
    (hf : OnCells g f) {α : ℝ} (ha : 0<α) (hb : α<1)
    (c : Point) {v w : Point} (hv : det2 v w≠0) (k : ℕ) (hk : k≤N+1)
    (hneg : ∀ X∈g.domain, X≤g.v k →
      CW2.normal α v w (pSub (f X) c)≤0 ∧ CW2.normal (1/α) v w (pSub (f X) c)≤0)
    (hpos : ∀ X∈g.domain, g.v k≤X →
      0≤CW2.normal α v w (pSub (f X) c) ∧ 0≤CW2.normal (1/α) v w (pSub (f X) c)) :
    OnCells g (fun X => CW2.corner α c v w (f X)) := by
  intro i hi t ht
  dsimp only
  have hm := mix_mem ht.1 ht.2 (g.step i hi).le
  rcases g.cell_side hi hk with h|h
  · have hh (X : ℝ) (hx : X∈Set.Icc (g.v i) (g.v (i+1))) :
        CW2.corner α c v w (f X)=f X := by
      have hs := hneg X (g.cell_mem hi hx) (hx.2.trans h)
      exact corner_past ha hb c hv _ hs.1 hs.2
    rw [hh _ hm,hh _ ⟨le_rfl,(g.step i hi).le⟩,hh _ ⟨(g.step i hi).le,le_rfl⟩]
    exact hf i hi t ht
  · have hh (X : ℝ) (hx : X∈Set.Icc (g.v i) (g.v (i+1))) :
        CW2.corner α c v w (f X)=(futureAffine α c v w).run (f X) := by
      have hs := hpos X (g.cell_mem hi hx) (h.trans hx.1)
      rw [corner_future hb c v w _ hs.1 hs.2,futureAffine_eval]
    rw [hh _ hm,hh _ ⟨le_rfl,(g.step i hi).le⟩,hh _ ⟨(g.step i hi).le,le_rfl⟩]
    exact hf.affine (futureAffine α c v w) i hi t ht

end CW2.Matched
