import CWL.HistoryAppend

/-! Explicit remaining local geometric data at a fixed first-reset/geometry
class. The old group assignment is NOT an extra datum: it is recovered from
the already conditioned true mask record. The field names separate the input
order on one oriented edge, separation of distinct open edges, the precomputed
first-reset table, and transport of the old edge through a mask cell. -/
noncomputable section
namespace CWL.Geometry
open CWL

abbrev StateBook (I E : Type) (r : ℕ) := (Fin r → I → Mask2) × (I → Option E)
def oldIn {I E r} (v : StateBook I E r) (i : I) : Prop := (groupsFromRecord v.1 i).isSome

def storedLabel {I E r} (v : StateBook I E r) (i : {i // oldIn v i}) : Fin r × Fin 2 :=
  (groupsFromRecord v.1 i.val).get i.property

def physicalHistory {A I E : Type} {L : ℕ} (w : A → Coord 2 L → ℝ)
    (x : I → ℝ) (s : ℕ) (e : A → ℕ → I → Option E) (r : ℕ) :=
  blockHistory (fun a t i => actualGateMask (w a) (inputTwo (x i)) (s+t)) e r

abbrev InBook {A I E : Type} {L : ℕ} (w : A → Coord 2 L → ℝ)
    (x : I → ℝ) (s : ℕ) (e : A → ℕ → I → Option E) (r : ℕ) (v : StateBook I E r) :=
  {a : A // physicalHistory w x s e r a = v}

def seenCoordinate {A I E : Type} {L : ℕ} (w : A → Coord 2 L → ℝ)
    (x : I → ℝ) (s r : ℕ) (v : StateBook I E r) (a : A) (i : {i // oldIn v i}) :=
  realizedPos (w a) (inputTwo (x i.val)) s r (storedLabel v i)

structure StepGeometry {A I E : Type} {L K : ℕ} (pid : I → Fin K) (w : A → Coord 2 L → ℝ)
    (x : I → ℝ) (s : ℕ) (e : A → ℕ → I → Option E) (r : ℕ) (v : StateBook I E r) where
  rank : {i // oldIn v i} → ℕ
  forward : (Fin r × Fin 2) → ℕ → Bool
  separate : ∀ (a : InBook w x s e r v) i j,
    storedLabel v i = storedLabel v j → rank i < rank j →
    seenCoordinate w x s r v a.val i < seenCoordinate w x s r v a.val j
  oriented : ∀ (a : InBook w x s e r v) i j,
    storedLabel v i = storedLabel v j → rank i = rank j → pid i.val < pid j.val →
    if forward (storedLabel v i) (rank i) then
      seenCoordinate w x s r v a.val i < seenCoordinate w x s r v a.val j
    else seenCoordinate w x s r v a.val j < seenCoordinate w x s r v a.val i
  firstMask : I → Mask2
  firstEdge : I → Option E
  oldEdge : {i // oldIn v i} → E
  cellOwner : E → Mask2 → Option E
  pastEdge : ∀ i, v.2 i.val = some (oldEdge i)
  unreset : ∀ (a : InBook w x s e r v) i, ¬ oldIn v i →
    actualGateMask (w a.val) (inputTwo (x i)) (s+r) = firstMask i ∧ e a.val (r+1) i = firstEdge i
  transport : ∀ (a : InBook w x s e r v) (i : {i // oldIn v i}),
    e a.val (r+1) i.val = cellOwner (oldEdge i) (actualGateMask (w a.val) (inputTwo (x i.val)) (s+r))

theorem stepGeometry_code {A I E : Type} [Fintype I] {L K : ℕ} (pid : I → Fin K) (inj : Function.Injective pid)
    (w : A → Coord 2 L → ℝ) (x : I → ℝ) (s : ℕ) (edge : A → ℕ → I → Option E) (r : ℕ)
    (v : StateBook I E r) (p : StepGeometry pid w x s edge r v) :
    Codes (fun a : InBook w x s edge r v => physicalHistory w x s edge (r+1) a.val)
      ((4*(K+1))^(2*(r*2))) := by
  classical
  apply next_hist_from_pair
  apply actual_layer_codes pid inj (fun a : InBook w x s edge r v => w a.val) (fun i => inputTwo (x i)) s r
    (oldIn v) (storedLabel v) ?_ p.rank p.forward p.separate p.oriented p.firstMask p.firstEdge
    p.oldEdge p.cellOwner (fun a => edge a.val (r+1)) p.unreset p.transport
  intro a i
  rw [groupsFromRecord_true w x s edge a.val v a.property i.val]
  exact (Option.some_get i.property).symm

/-- Once the shared first-reset table/geometry is fixed, the subsequent
mask/edge trace uses only the advertised rank-cut budget, not an independent
choice of a label or an edge ID for every sample. -/
theorem physical_block_codes {A I E : Type} [Fintype I] {L K : ℕ} (pid : I → Fin K) (inj : Function.Injective pid)
    (w : A → Coord 2 L → ℝ) (x : I → ℝ) (s k : ℕ) (edge : A → ℕ → I → Option E)
    (init : ∀ a b, edge a 0 = edge b 0)
    (p : ∀ r < k, ∀ v : StateBook I E r, (∃ a, physicalHistory w x s edge r a = v) →
      Nonempty (StepGeometry pid w x s edge r v)) :
    Codes (physicalHistory w x s edge k) ((4*(K+1))^(4*k^2)) := by
  apply ordered_layer_product
  · refine ⟨fun _ => 0, fun a b _ => ?_⟩
    exact Prod.ext (by funext t; exact Fin.elim0 t) (init a b)
  · intro r hr v
    refine ⟨r*2,by omega,?_⟩
    by_cases hv : ∃ a, physicalHistory w x s edge r a = v
    · exact stepGeometry_code pid inj w x s edge r v (Classical.choice (p r hr v hv))
    · exact ⟨fun a => False.elim (hv ⟨a.val,a.property⟩),fun a _ _ => False.elim (hv ⟨a.val,a.property⟩)⟩

end CWL.Geometry
