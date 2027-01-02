import CWL.LayoutKeys

/-! Replay of a single layer after first-reset classification. The older
ordered subset is the only part requiring a rank-cut code; its complement,
including new first resets with known edges, is supplied by the first-reset
polynomial table. -/
noncomputable section
namespace CWL
open Geometry

abbrev Mask2 := Fin 2 → GateSign

def mergeMasks {I : Type} (old : I → Prop) [DecidablePred old]
    (first : I → Mask2) (later : {i // old i} → Mask2) (i : I) : Mask2 :=
  if h : old i then later ⟨i,h⟩ else first i

/-- In each old-edge/mask cell there is at most one surviving target edge;
the lookup is shared within the fixed geometric history. No list of edge
identifiers (one per sample) is charged as independent data. -/
def mergeEdges {I E : Type} (old : I → Prop) [DecidablePred old]
    (oldEdge : {i // old i} → E) (lookup : E → Mask2 → Option E)
    (firstEdge : I → Option E) (later : {i // old i} → Mask2) (i : I) : Option E :=
  if h : old i then lookup (oldEdge ⟨i,h⟩) (later ⟨i,h⟩) else firstEdge i

theorem codes_replayed_layer {A I E : Type} [Fintype I] {T K : ℕ}
    (pid : I → Fin K) (hinj : Function.Injective pid)
    (old : I → Prop) [DecidablePred old]
    (g : {i // old i} → Fin T) (erank : {i // old i} → ℕ)
    (forward : Fin T → ℕ → Bool)
    (pos : A → {i // old i} → ℝ)
    (distinctEdges : ∀ a i j, g i = g j → erank i < erank j → pos a i < pos a j)
    (oneEdge : ∀ a i j, g i = g j → erank i = erank j → pid i.val < pid j.val →
      if forward (g i) (erank i) then pos a i < pos a j else pos a j < pos a i)
    (slope bias : A → Fin T → Fin 2 → ℝ)
    (firstMask : I → Mask2) (firstEdge : I → Option E)
    (oldEdge : {i // old i} → E) (lookup : E → Mask2 → Option E)
    (mask : A → I → Mask2) (target : A → I → Option E)
    (hold : ∀ a (i : {i // old i}) v, mask a i.val v =
      gateSign (slope a (g i) v * pos a i + bias a (g i) v))
    (hnew : ∀ a i, ¬ old i → mask a i = firstMask i ∧ target a i = firstEdge i)
    (howner : ∀ a (i : {i // old i}), target a i.val = lookup (oldEdge i) (mask a i.val)) :
    Codes (fun a => (mask a, target a)) ((4*(K+1))^(2*T)) := by
  classical
  have hsub : Function.Injective (fun i : {i // old i} => pid i.val) := fun _ _ e => Subtype.ext (hinj e)
  have h := two_gates_from_edges (fun i : {i // old i} => pid i.val) hsub g erank forward pos
    distinctEdges oneEdge slope bias
  apply h.determines
  intro a b code
  have shared (i : {i // old i}) : mask a i.val = mask b i.val := by
    funext v
    exact (hold a i v).trans ((congrFun (congrFun code i) v).trans (hold b i v).symm)
  apply Prod.ext
  · funext i
    by_cases h : old i
    · exact shared ⟨i,h⟩
    · exact (hnew a i h).1.trans (hnew b i h).1.symm
  · funext i
    by_cases h : old i
    · exact (howner a ⟨i,h⟩).trans ((congrArg (lookup (oldEdge ⟨i,h⟩)) (shared ⟨i,h⟩)).trans
        (howner b ⟨i,h⟩).symm)
    · exact (hnew a i h).2.trans (hnew b i h).2.symm

end CWL
