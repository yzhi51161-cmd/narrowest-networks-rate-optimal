import CWL.BAssembly
import CWL.CanonicalTwo
import CWL.BlockCodes

/-! Transfer parameter-space geometry to the exact networks of the packing
argument. A single fixed choice of representation is used for BOTH the
good set and the readout. -/
noncomputable section
namespace CWL
open CW4
abbrev ParamGood := (L : ℕ) → (Coord 2 L → ℝ) → ℝ → ℝ → Prop

def chosenTwo (L : ℕ) (n : Net 0 1 1) : Coord 2 L → ℝ := by
  classical
  exact if h : BoundWidth 2 n ∧ n.depth ≤ L then
    Classical.choose (canonical_two n h.1 h.2) else 0

theorem chosenTwo_spec {L} (n : Net 0 1 1) (hw : BoundWidth 2 n) (hd : n.depth ≤ L)
    {x : ℝ} (hx : x ∈ seg) : BPack.scalar n x = scalarTwo (chosenTwo L n) x := by
  classical
  rw [chosenTwo,dif_pos ⟨hw,hd⟩]
  exact (Classical.choose_spec (canonical_two n hw hd)) x hx

def pullGood (G : ParamGood) : BPack.GoodPred :=
  fun L n ε x => G L (chosenTwo L n) ε x

abbrev keptModels {I : Type} (G : ParamGood) (L : ℕ) (ε : ℝ) (x : I → ℝ) :=
  {w : Coord 2 L → ℝ // ∀ i, G L w ε (x i)}

def readBits {I : Type} {G : ParamGood} {L : ℕ} {ε : ℝ} {x : I → ℝ}
    (a : keptModels G L ε x) (i : I) : Bool :=
  decide (BPack.baseline (x i) ≤ scalarTwo a.val (x i))

theorem word_set_subset {K} (G : ParamGood) (L : ℕ) (ε : ℝ) (x : Fin K → ℝ)
    (s : Finset (Fin K)) (hx : ∀ i, x i ∈ seg) :
    BPack.signsOn (pullGood G) L ε x s ⊆
      observed (readBits (G:=G) (L:=L) (ε:=ε) (x:=fun i : ↥sᶜ => x i)) := by
  classical
  intro word hm
  obtain ⟨n,hw,hd,h⟩ : ∃ n : Net 0 1 1, BoundWidth 2 n ∧ n.depth ≤ L ∧
      ∀ i : ↥sᶜ, pullGood G L n ε (x i) ∧ word i = decide (BPack.baseline (x i) ≤ BPack.scalar n (x i)) := by
    simpa only [BPack.signsOn, Finset.mem_filter,Finset.mem_univ,true_and] using hm
  apply (mem_observed ..).2
  refine ⟨⟨chosenTwo L n,fun i => (h i).1⟩,?_⟩
  funext i
  rw [(h i).2,chosenTwo_spec n hw hd (hx i)]
  rfl

theorem pull_blockCount (G : ParamGood) (C : ℕ)
    (h : ∀ M L K, 0 < L → L ≤ M^4 → 0 < K → ∀ ε : ℝ, 0 < ε →
      ∀ (x : Fin K → ℝ), (∀ i, x i ∈ seg) → StrictMono x → ∀ s : Finset (Fin K),
      Codes (readBits (G:=G) (L:=L) (ε:=ε) (x:=fun i : ↥sᶜ => x i))
        ((K+M^4+2)^(C*M^6))) : BPack.BlockCount (pullGood G) C := by
  intro M L K ε x s hL hM hK he hx ho
  exact (Finset.card_le_card (word_set_subset G L ε x s hx)).trans
    ((codes_iff_card ..).1 (h M L K hL hM hK ε he x hx ho s))

theorem pull_badIntervals (G : ParamGood) (C : ℕ)
    (h : ∀ L : ℕ, ∀ ε : ℝ, ∀ w : Coord 2 L → ℝ, 0 < L → 0 < ε → ε < 1/16 →
      (∀ x ∈ seg, ∀ y ∈ seg, x ≤ y → scalarTwo w x = scalarTwo w y → y-x ≤ 16*ε) →
      ∃ (J : ℕ) (a b : Fin J → ℝ),
        J ≤ C*L^3 ∧ (∀ j, a j ≤ b j) ∧
        (∑ j : Fin J, (b j-a j)) ≤ (C : ℝ)*(L : ℝ)^3*ε ∧
        ∀ x ∈ seg, (∀ j, x ∉ Set.Icc (a j) (b j)) → G L w ε x) :
    BPack.BadIntervals (pullGood G) C := by
  intro L ε n hL hε he hw hd hf
  apply h L ε (chosenTwo L n) hL hε he
  intro x hx y hy hxy e
  exact hf x hx y hy hxy ((chosenTwo_spec n hw hd hx).trans (e.trans (chosenTwo_spec n hw hd hy).symm))

end CWL
