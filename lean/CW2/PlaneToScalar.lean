import CW2.Scalar
import CW2.HingeWord
import CW2.SmoothBall

noncomputable section
open Set
namespace CW2

/-- Written explicitly to distinguish the Euclidean norm from the default max product metric. -/
def planeError (z w : Point) := Real.sqrt ((z.1-w.1)^2+(z.2-w.2)^2)

theorem abs_y_error_le (z w : Point) : |z.2-w.2| ≤ planeError z w := by
  unfold planeError
  rw [← Real.sqrt_sq_eq_abs (z.2-w.2)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem planeError_le_sum (z w : Point) :
    planeError z w ≤ |z.1-w.1|+|z.2-w.2| := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
  nlinarith [sq_abs (z.1-w.1),sq_abs (z.2-w.2),mul_nonneg (abs_nonneg (z.1-w.1)) (abs_nonneg (z.2-w.2))]

def ApproximatesShear (α : ℝ) (L : ℕ) (P : ℝ → ℝ) : Prop :=
  ∀ (K : Set Point), IsCompact K → (∀ z ∈ K, z.1 ∈ Dyadic.interval) →
    ∀ δ : ℝ, 0<δ → ∃ N : Net, N.depth ≤ L ∧
      ∀ z ∈ K, planeError (N.eval α z) (shearY P z) < δ

theorem approxShear_of_compiles {α : ℝ} {L : ℕ} {P : ℝ → ℝ}
    (h : Compiles α L (shearY P)) : ApproximatesShear α L P := by
  intro K hK _ δ hδ
  obtain ⟨N,hd,he⟩ := h K hK
  refine ⟨N,hd,?_⟩
  intro z hz
  rw [he hz]
  simpa [planeError] using hδ

theorem scalar_of_plane {α E T : ℝ} {L : ℕ} {f P : ℝ → ℝ}
    (hP : ∀ x ∈ Dyadic.interval, |P x-f x| ≤ E) (hgap : E<T)
    (hp : ApproximatesShear α L P) :
    ∃ φ : ScalarNet, φ.depth ≤ L ∧ ∀ x ∈ Dyadic.interval, |φ.eval α x-f x| ≤ T := by
  let K : Set Point := Dyadic.interval ×ˢ ({0} : Set ℝ)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_singleton
  obtain ⟨N,hd,he⟩ := hp K hk (fun _ hz => hz.1) (T-E) (sub_pos.mpr hgap)
  have hs : ∀ x∈Dyadic.interval, |(N.eval α (x,0)).2-P x| < T-E := by
    intro x hx
    have h := (abs_y_error_le _ _).trans_lt (he (x,0) (show (x,(0:ℝ))∈K from ⟨hx,by simp⟩))
    simpa [shearY] using h
  obtain ⟨φ,hφ,ha⟩ := scalar_from_shear hP N hd hs
  exact ⟨φ,hφ,fun x hx => by have h := ha x hx; linarith⟩

end CW2
