import CW2.BendTrace
import CW2.AffineFamily

noncomputable section
namespace CW2.Matched
open CW2.Stability

/-- The two actual affine factors of the already verified ordinary corner.
The first normal is reversed before the common activation; post-affine
restores its sign and rescales the second activation by 1/α. -/
def bendA (α : ℝ) (b : Bend) : Affine :=
  (⟨-1,0,0,1,0,0⟩ : Affine).after (encode α b.center b.vin b.vout)

def bendB (α : ℝ) (b : Bend) : Affine :=
  (decode α b.center b.vin b.vout).after ⟨-1,0,0,1/α,0,0⟩

theorem bendA_eval (α : ℝ) (b : Bend) (z : Point) :
    (bendA α b).run z=(-((encode α b.center b.vin b.vout).run z).1,
      ((encode α b.center b.vin b.vout).run z).2) := by
  rw [bendA,Affine.run_after]
  simp [Affine.run]

theorem bendB_eval (α : ℝ) (b : Bend) (z : Point) :
    (bendB α b).run z=(decode α b.center b.vin b.vout).run (-z.1,z.2/α) := by
  rw [bendB,Affine.run_after]
  congr 1 <;> apply Prod.ext <;> simp [Affine.run] <;> ring

theorem bend_layer_eq (α : ℝ) (b : Bend) : oneLayer α (bendA α b) (bendB α b)=b.run α := by
  funext z
  unfold oneLayer
  rw [bendB_eval,bendA_eval,encode_eval,decode_eval] <;> rfl

def layerPair (α ε : ℝ) (f : ℝ→Bend) : LayerPair :=
  ⟨bendA α (f 0),bendB α (f 0),bendA α (f ε),bendB α (f ε)⟩

theorem refChain_layerPair (α ε : ℝ) (fs : List (ℝ→Bend)) :
    refChain α (fs.map (layerPair α ε))=runBends α (fs.map fun f => f 0) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [refChain,LayerPair.ref,layerPair,runBends,bend_layer_eq,ih]

theorem altChain_layerPair (α ε : ℝ) (fs : List (ℝ→Bend)) :
    altChain α (fs.map (layerPair α ε))=runBends α (fs.map fun f => f ε) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [altChain,LayerPair.alt,layerPair,runBends,bend_layer_eq,ih]

theorem matchedBases_append (α δ : ℝ) (ps qs : List LayerPair) (a a' : Point) :
    matchedBases α δ (ps++qs) a a' ↔ matchedBases α δ ps a a' ∧
      matchedBases α δ qs (refChain α ps a) (altChain α ps a') := by
  induction ps generalizing a a' with
  | nil => simp [matchedBases,refChain,altChain]
  | cons p ps ih => simp [matchedBases,refChain,altChain,Function.comp_apply,ih,and_assoc]

theorem layerPair_baseAligned {α δ ε : ℝ} (f : ℝ→Bend) (a a' : Point)
    (h1 : |((encode α (f ε).center (f ε).vin (f ε).vout).run a').1-
      ((encode α (f 0).center (f 0).vin (f 0).vout).run a).1| ≤
        δ*|((encode α (f 0).center (f 0).vin (f 0).vout).run a).1|)
    (h2 : |((encode α (f ε).center (f ε).vin (f ε).vout).run a').2-
      ((encode α (f 0).center (f 0).vin (f 0).vout).run a).2| ≤
        δ*|((encode α (f 0).center (f 0).vin (f 0).vout).run a).2|) :
    (layerPair α ε f).baseAligned δ a a' := by
  unfold LayerPair.baseAligned layerPair
  dsimp only
  rw [bendA_eval,bendA_eval]
  constructor
  · change abs (-((encode α (f ε).center (f ε).vin (f ε).vout).run a').1-
        -((encode α (f 0).center (f 0).vin (f 0).vout).run a).1) ≤
        δ*abs (-((encode α (f 0).center (f 0).vin (f 0).vout).run a).1)
    rw [show -((encode α (f ε).center (f ε).vin (f ε).vout).run a').1-
        -((encode α (f 0).center (f 0).vin (f 0).vout).run a).1 =
      -(((encode α (f ε).center (f ε).vin (f ε).vout).run a').1-
        ((encode α (f 0).center (f 0).vin (f 0).vout).run a).1) by ring,abs_neg,abs_neg]
    exact h1
  · exact h2

theorem bendA_cont (α : ℝ) (f : ℝ→Bend)
    (hv : ContinuousAt (fun t => (f t).vin) 0) (hw : ContinuousAt (fun t => (f t).vout) 0)
    (hdet : det2 (f 0).vin (f 0).vout≠0) :
    LinearContinuousAt0 (fun t => bendA α (f t)) := by
  have h := (ContAffine.const (⟨-1,0,0,1,0,0⟩ : Affine)).after
      (encode_contAt α (c := fun _ => (0:Point)) continuousAt_const hv hw hdet)
  exact h.linearContinuous

theorem bendB_cont {α : ℝ} (_ha : 0 < α) (_hb : α < 1) (f : ℝ→Bend)
    (hv : ContinuousAt (fun t => (f t).vin) 0) (hw : ContinuousAt (fun t => (f t).vout) 0) :
    LinearContinuousAt0 (fun t => bendB α (f t)) := by
  have h := (decode_contAt α (c := fun _ => (0:Point)) continuousAt_const hv hw).after
      (ContAffine.const (⟨-1,0,0,1/α,0,0⟩ : Affine))
  exact h.linearContinuous

end CW2.Matched
