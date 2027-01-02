import CW4.Basic

noncomputable section
namespace CW3
open CW4 Set

/-- A genuine CW4.Net with all hidden layers of width three, exact on each
given compact set. The bound on depth is independent of the compact set. -/
def Compiles {i o : ℕ} (d : ℕ) (F : V i → V o) : Prop :=
  ∀ K : Set (V i), IsCompact K →
    ∃ N : Net 0 i o, ExactWidth 3 N ∧ N.depth ≤ d ∧ EqOn N.eval F K

def affRows {i o : ℕ} (A : Fin o → Fin i → ℝ) (b : V o) : Aff i o where
  toFun x j := (∑ k, A j k * x k) + b j
  linear := {
    toFun := fun x j => ∑ k, A j k * x k
    map_add' := by
      intro x y; funext j; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro s x; funext j; simp [mul_left_comm, Finset.mul_sum] }
  map_vadd' := by intro x y; funext j; simp [mul_add, Finset.sum_add_distrib, add_assoc]

@[simp] theorem affRows_apply {i o : ℕ} (A : Fin o → Fin i → ℝ) (b : V o) (x : V i) (j : Fin o) :
    affRows A b x j = (∑ k, A j k * x k) + b j := rfl

def vec3 (x y z : ℝ) : V 3 := ![x,y,z]
@[simp] theorem vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] theorem vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] theorem vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

def aff3 (a b c d e f g h i j k l : ℝ) : Aff 3 3 :=
  affRows ![![a,b,c],![e,f,g],![i,j,k]] ![d,h,l]

@[simp] theorem aff3_zero (a b c d e f g h i j k l : ℝ) (x : V 3) :
    aff3 a b c d e f g h i j k l x 0 = a*x 0+b*x 1+c*x 2+d := by
  simp [aff3,Fin.sum_univ_three]
@[simp] theorem aff3_one (a b c d e f g h i j k l : ℝ) (x : V 3) :
    aff3 a b c d e f g h i j k l x 1 = e*x 0+f*x 1+g*x 2+h := by
  simp [aff3,Fin.sum_univ_three]
@[simp] theorem aff3_two (a b c d e f g h i j k l : ℝ) (x : V 3) :
    aff3 a b c d e f g h i j k l x 2 = i*x 0+j*x 1+k*x 2+l := by
  simp [aff3,Fin.sum_univ_three]

theorem continuous_net {i o} (N : Net 0 i o) : Continuous N.eval := by
  induction N with
  | out A => exact A.continuous_of_finiteDimensional
  | layer A tail ih =>
    apply ih.comp
    exact continuous_pi (fun j => by
      unfold act rho
      exact ((continuous_apply j).comp A.continuous_of_finiteDimensional).max (continuous_const.mul ((continuous_apply j).comp A.continuous_of_finiteDimensional)))

theorem Compiles.affine {i o : ℕ} (A : Aff i o) : Compiles 0 A :=
  fun K _ => ⟨Net.out A, by simp [ExactWidth,Net.widths], by rfl, fun x _ => rfl⟩

theorem Compiles.mono {i o : ℕ} {d e : ℕ} {F : V i → V o}
    (h : Compiles d F) (hle : d ≤ e) : Compiles e F := by
  intro K hK
  obtain ⟨N,hW,hD,hN⟩ := h K hK
  exact ⟨N,hW,hD.trans hle,hN⟩

theorem Compiles.seq {i j o : ℕ} {d e : ℕ} {F : V i → V j} {G : V j → V o}
    (hF : Compiles d F) (hG : Compiles e G) : Compiles (d+e) (G ∘ F) := by
  intro K hK
  obtain ⟨N,hW,hD,hN⟩ := hF K hK
  obtain ⟨M,hW',hD',hM⟩ := hG (N.eval '' K) (hK.image (continuous_net N))
  refine ⟨N.thenNet M,?_,by simpa using Nat.add_le_add hD hD',?_⟩
  · intro b hb
    rw [Net.widths_thenNet, List.mem_append] at hb
    exact hb.elim (hW b) (hW' b)
  · intro x hx
    rw [Net.eval_thenNet,hM ⟨x,hx,rfl⟩,hN hx]
    rfl

theorem Compiles.congr {i o : ℕ} {d : ℕ} {F G : V i → V o}
    (h : Compiles d F) (heq : F = G) : Compiles d G := heq ▸ h

/-- Selective ReLU; coordinates marked false are exact pass-through affine
rows, achieved by bias shifts on compact sets and the terminal affine map. -/
def maskMap {i : ℕ} (A : Aff i 3) (M : Fin 3 → Bool) (x : V i) : V 3 :=
  fun j => if M j then max (A x j) 0 else A x j

theorem Compiles.mask {i : ℕ} (A : Aff i 3) (M : Fin 3 → Bool) : Compiles 1 (maskMap A M) := by
  intro K hK
  have hb (j : Fin 3) : ∃ B : ℝ, ∀ x ∈ K, 0 ≤ A x j+B := by
    obtain ⟨b,hb⟩ := (hK.image ((continuous_apply j).comp A.continuous_of_finiteDimensional)).bddBelow
    exact ⟨-b,fun x hx => by have hh : b ≤ A x j := hb ⟨x,hx,rfl⟩; linarith⟩
  choose B hB using hb
  let shift : V 3 := fun j => if M j then 0 else B j
  let A' : Aff i 3 := A + AffineMap.const ℝ _ shift
  let D : Aff 3 3 := AffineMap.id ℝ _ + AffineMap.const ℝ _ (-shift)
  let N : Net 0 i 3 := .layer A' (.out D)
  refine ⟨N,by simp [N,ExactWidth,Net.widths],by rfl,?_⟩
  intro x hx
  funext j
  have hA : A' x j = A x j + shift j := by rfl
  have hD (y : V 3) : D y j = y j - shift j := by rfl
  change D (act 0 (A' x)) j = maskMap A M x j
  rw [hD]
  simp only [act, rho, zero_mul,hA,maskMap,shift]
  by_cases h : M j = true
  · simp [h]
  · simp [h,max_eq_left (hB j x hx)]

end CW3
