import CWL.CapacityBase
import CWL.Encoding

noncomputable section
open CW4
namespace CWL

theorem encode_net_bit {N L} (hN : 1 ≤ N) {α : ℝ} (n : Net α 1 1)
    (hb : BoundWidth N n) (hd : n.depth ≤ L) :
    ∃ w : Coord N L → ℝ, ∀ x : ℝ,
      bit (n.eval (vec1 x) 0) =
        bit (affineStep (weights w n.depth) (run α (weights w) (fun _ => x) n.depth)
          (Fin.castLE hN (0 : Fin 1))) := by
  obtain ⟨W,hw⟩ := encodeNet n hN hN hb
  let w : Coord N L → ℝ := fun p => W p.1.val p.2.1 p.2.2
  have ht (k : ℕ) (hk : k ≤ L) : weights w k = W k := by
    funext j r; simp [weights,w,tick_val hk]
  refine ⟨w,fun x => ?_⟩
  rw [run_congr α (weights w) W _ n.depth (fun k hk => ht k (by omega)),ht _ hd]
  exact (congrArg (fun y : V 1 => bit (y 0)) (hw (fun _ => x))).symm

theorem not_shatters (hw : WarrenBound) (N : ℕ) (hN : 1 ≤ N) :
    ∃ D : ℕ, 0 < D ∧ ∀ (α : ℝ), α ≤ 1 → ∀ (L : ℕ), 1 ≤ L →
      ∀ (x : Fin (D*L^2) → ℝ), ∃ σ : Fin (D*L^2) → Bool,
      ∀ n : Net α 1 1, BoundWidth N n → n.depth ≤ L →
      ∃ i, bit (n.eval (vec1 (x i)) 0) ≠ σ i := by
  obtain ⟨D,hD,h⟩ := missing_label hw N hN
  refine ⟨D,hD,fun α ha L hL x => ?_⟩
  obtain ⟨s,hs⟩ := h α ha L hL x
  refine ⟨s,fun n hn hd => ?_⟩
  obtain ⟨w,hw'⟩ := encode_net_bit hN n hn hd
  obtain ⟨i,hi⟩ := hs ⟨n.depth,by omega⟩ w
  exact ⟨i,by rw [hw']; exact hi⟩

end CWL
