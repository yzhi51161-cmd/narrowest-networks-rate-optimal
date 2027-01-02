import CWL.WindowBudget
import CWL.ParamTransfer

/-! Reduction of the width-two counting half to a concrete small geometric
history and edge-order semantics. No counting assumption is made in this
geometric premise; final loop-erasure and spine construction remain separate. -/
noncomputable section
namespace CWL.Geometry
open CWL

abbrev ModelOn {K : ℕ} (G : ParamGood) (L : ℕ) (ε : ℝ) (x : Fin K → ℝ) (s : Finset (Fin K)) :=
  keptModels G L ε (fun i : ↥sᶜ => x i)

def PhysicalGeometry (G : ParamGood) : Prop :=
  ∀ L K : ℕ, 0 < L → 0 < K → ∀ ε : ℝ, 0 < ε → ∀ x : Fin K → ℝ,
    (∀ i, x i ∈ CW4.seg) → StrictMono x → ∀ s : Finset (Fin K),
    ∃ (E : Type) (F : EdgeTransport (E:=E)
      (fun a : ModelOn G L ε x s => historyCode a.val) Subtype.val (fun i : ↥sᶜ => x i)),
      ∀ j r, j+r<L → ∀ h v, (∃ a, HistGeo F j r h v a) →
        Nonempty (LayoutAt (fun i : ↥sᶜ => i.val) F j r h v)

theorem blockCount_of_physical (hw : WarrenBound) (G : ParamGood) (hphys : PhysicalGeometry G) :
    ∃ C : ℕ, BPack.BlockCount (pullGood G) C := by
  obtain ⟨C,pass⟩ := geometric_entropy hw
  refine ⟨C,pull_blockCount G C ?_⟩
  intro M L K hL hm hK ε he x hx ho s
  obtain ⟨E,F,hF⟩ := hphys L K hL hK ε he x hx ho s
  have hM : 0 < M := by
    by_contra hz
    have e : M=0 := by omega
    simp [e] at hm
    omega
  exact pass (ModelOn G L ε x s) (↥sᶜ) E M K L hM hK hm Subtype.val
    (fun i => x i) (fun i => BPack.baseline (x i)) (fun i => i.val) Subtype.val_injective F hF

#print axioms blockCount_of_physical
end CWL.Geometry
