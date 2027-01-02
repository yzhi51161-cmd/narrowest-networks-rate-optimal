import CWL.AffineEncoding
import CW4.Basic

noncomputable section
open CW4
namespace CWL

theorem encodeNet {α : ℝ} {i o N} (n : Net α i o) (hi : i ≤ N) (ho : o ≤ N)
    (hw : BoundWidth N n) :
    ∃ W : ℕ → Row N, ∀ y : V N,
      restrictVec ho (affineStep (W n.depth) (run α W y n.depth)) =
        n.eval (restrictVec hi y) := by
  induction n with
  | out A =>
    exact ⟨fun _ => encodeAffine hi A, fun y => encodeAffine_correct hi ho A y⟩
  | @layer i h o A t ih =>
    have hh : h ≤ N := hw h (by simp [Net.widths])
    have ht : BoundWidth N t := fun d hd => hw d (by simp [Net.widths, hd])
    obtain ⟨U,hU⟩ := ih hh ho ht
    let W : ℕ → Row N := fun k => match k with
      | 0 => encodeAffine hi A
      | k+1 => U k
    refine ⟨W, fun y => ?_⟩
    change restrictVec ho (affineStep (U t.depth) (run α W y (t.depth+1))) = _
    rw [run_shift]
    change restrictVec ho (affineStep (U t.depth)
      (run α U (act α (affineStep (encodeAffine hi A) y)) t.depth)) = _
    rw [hU]
    change t.eval (act α (restrictVec hh (affineStep (encodeAffine hi A) y))) = _
    rw [encodeAffine_correct]; rfl

end CWL
