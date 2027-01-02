import CW4.Registers
import CW4.Stagger

/-! Construct the three coarse outputs before reusing the live input register.
    Every scalar routine is an actual layer-counted program in compact closure. -/
noncomputable section
namespace CW4.Upper
open Set

theorem Addable.mono_depth {m α d D S R g} (h : Addable (m:=m) α d S R g) (hle : d≤D) :
    Addable α D S R g := ⟨h.cont,fun i hi c X hX hR => (h.run i hi c X hX hR).mono_depth hle⟩

def initAff {m} (y : Fin m) : Aff 1 m :=
  LinearMap.toAffineMap {
    toFun := fun x i => if i=y then x 0 else 0
    map_add' := by intro x z; funext i; by_cases h : i=y <;> simp [h]
    map_smul' := by intro c x; funext i; by_cases h : i=y <;> simp [h] }

def filled {m} (y : Fin m) (g : Fin m→ℝ→ℝ) (n : ℕ) : State m :=
  fun t i => if i=y then t else if i.val < n then g i t else 0

theorem filled_cont {m} (y : Fin m) (g : Fin m→ℝ→ℝ) (n : ℕ)
    (hg : ∀j, j≠y → ContinuousOn (g j) seg) : ContinuousOn (filled y g n) seg := by
  apply continuousOn_pi.mpr; intro i
  by_cases hi : i=y
  · simpa only [filled,if_pos hi] using (continuousOn_id : ContinuousOn id seg)
  · by_cases h : i.val<n
    · simpa only [filled,if_neg hi,if_pos h] using hg i hi
    · simp only [filled,if_neg hi,if_neg h]; exact continuousOn_const

/-- Sequentially fill every non-input register; a previously used dirty
    register is necessarily returned to its prescribed old value. -/
theorem fill_registers {m α D} (y : Fin m) (g : Fin m→ℝ→ℝ)
    (hg : ∀ j, j≠y → Addable α D ({y} : Set (Fin m)) (fun t _ => t) (g j)) :
    Tracks α m (m*D) seg vec1 (filled y g m) := by
  suffices ∀ n : ℕ, n ≤ m → Tracks α m (n*D) seg vec1 (filled y g n) from this m le_rfl
  intro n; induction n with
  | zero =>
    intro _; simp only [Nat.zero_mul]
    apply (Tracks.affine vec1 (initAff y)).congr (eqOn_refl _ _)
    intro t ht; funext i; by_cases h : i=y <;> simp [Function.comp_apply,initAff,vec1,filled,h]
  | succ n ih =>
    intro hn
    let j : Fin m := ⟨n,by omega⟩
    have hj : j.val=n := rfl
    have h0 := ih (by omega)
    by_cases hy : j=y
    · have hEq : filled y g n = filled y g (n+1) := by
        funext t l; by_cases hl : l=y
        · simp [filled,hl]
        · have hh : l.val ≠ n := fun he => hl ((Fin.ext (he.trans hj.symm)).trans hy)
          have he : l.val<n+1 ↔ l.val<n := by omega
          simp [filled,hl,he]
      rw [←hEq]; exact h0.mono_depth (by rw [Nat.succ_mul]; omega)
    · have hc := filled_cont y g n (fun i hi => (hg _ hi).cont)
      have hh := (hg j hy).run j (by simpa) 1 (filled y g n) hc (by
        intro t k hk; obtain rfl : k=y := hk; simp [filled])
      have hs := tracks_chain h0 hc hh
      rw [Nat.succ_mul]
      apply hs.congr (eqOn_refl _ _)
      intro t ht; funext l
      by_cases hl : l=j
      · subst l; simp [filled,plus,hy,hj]
      · have hh' : l.val ≠ n := fun he => hl (Fin.ext (he.trans hj.symm))
        have he : l.val<n+1 ↔ l.val<n := by omega
        simp [filled,plus,hl,he]

theorem lineCover_div {p : ℝ→ℝ} (hp : LineCover p) (h : ℝ) :
    LineCover (fun t=> p t/h) := by
  classical
  obtain ⟨S,hS⟩ := hp
  refine ⟨S.image (fun l => (l.1/h,l.2/h)),fun t ht => ?_⟩
  obtain ⟨l,hl,he⟩ := hS t ht
  refine ⟨(l.1/h,l.2/h),Finset.mem_image_of_mem _ hl,?_⟩
  dsimp; rw [he]; ring

def payload (B : ℝ) (p : ℝ→ℝ) (t : ℝ) := 1/4+(p t-t)/B
def coarse (h γ : ℝ) (g : ℝ→ℝ) (q : ℝ→ℝ) (r : ℝ→ℝ) (t : ℝ) :=
  let u := q t/h-γ
  u-g u+r t

private theorem unary_id (α : ℝ) : Unary α 0 univ id := by
  refine ⟨continuousOn_id,fun K hK h => ?_⟩
  convert (ApproxOn.affine (K:=K) (w:=2) (α:=α) (aff2 1 0 0 1 1 0)) using 1
  funext x i; fin_cases i <;> simp [planeShear,vec2] <;> ring

/-- Conditional on the supplied scalar shears and one periodic extension,
    this compiler produces the entire encoded state for arbitrary m. -/
theorem encoded_trace {m n d α} (hα : 0<α) (hα' : α<1)
    (y : Fin m) (S : Set (Fin m)) [DecidablePred (·∈S)]
    (spare : ∀ j∉({y}:Set (Fin m)), ∃ k∉({y}:Set (Fin m)), k≠j)
    (h B : ℝ) (γ : Fin m→ℝ) (p : Fin m→ℝ→ℝ) (hp : ∀ i, Unary α n seg (p i))
    (G : ℝ→ℝ) (hG : GlobalApprox α 2 d (planeShear G)) :
    let r := payload B (p y)
    let g := fun i => if i∈S then coarse h (γ i) G (p i) r else p i
    Tracks α m (m*(4*n+d)) seg vec1 (filled y g m) ∧ ContinuousOn (filled y g m) seg := by
  classical
  let R : State m := fun t _ => t
  let H : Set (Fin m) := {y}
  have atom (i : Fin m) : Addable α n H R (p i) :=
    addable_unary hα hα' y (by simp [H]) continuousOn_id (fun _ h => h) (hp i)
  have atId : Addable α 0 H R id :=
    addable_unary hα hα' y (by simp [H]) continuousOn_id (fun t _ => mem_univ t) (unary_id α)
  have rE : Addable α n H R (payload B (p y)) := by
    have hh := (addable_const (α:=α) (S:=H) R (1/4)).add (((atom y).sub atId).smul B⁻¹)
    change Addable α n H R (fun t => 1/4 + (p y t-t)/B)
    simpa [div_eq_mul_inv,mul_comm,Function.id_def] using hh
  have code (i : Fin m) : Addable α (4*n+d) H R (coarse h (γ i) G (p i) (payload B (p y))) := by
    let u := fun t => p i t/h-γ i
    have hU : Addable α n H R u := by
      have hh := ((atom i).smul h⁻¹).sub (addable_const (α:=α) (S:=H) R (γ i))
      simpa [u,div_eq_mul_inv,mul_comm] using hh
    have hC := (hU.sub (hU.borrow hα hα' hG spare)).add rE
    exact hC.mono_depth (by omega)
  dsimp only
  let g := fun i => if i∈S then coarse h (γ i) G (p i) (payload B (p y)) else p i
  have hg (i : Fin m) : Addable α (4*n+d) H R (g i) := by
    by_cases hi : i∈S
    · simpa only [g,if_pos hi] using code i
    · simpa only [g,if_neg hi] using (atom i).mono_depth (show n≤4*n+d by omega)
  exact ⟨fill_registers y g (fun i _ => hg i),filled_cont _ _ _ (fun i _ => (hg i).cont)⟩

end CW4.Upper
