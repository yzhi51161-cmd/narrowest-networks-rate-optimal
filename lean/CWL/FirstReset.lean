import CWL.CapacityBase
import Mathlib.Algebra.MvPolynomial.CommRing

noncomputable section
open MvPolynomial
namespace CWL

/-- Prefix predicate: the gate at time r itself is allowed to reset. -/
def beforeReset {N : ℕ} (F : ℕ → Vec N) (r : ℕ) : Prop :=
  ∀ t < r, ∀ j, 0 < F t j

def uncutState {N L} (s : ℕ) (z : Fin N → Poly N L) : ℕ → Fin N → Poly N L
  | 0 => z
  | r+1 => polyAffine (s+r) (uncutState s z r)

def uncutGate {N L} (s : ℕ) (z : Fin N → Poly N L) (r : ℕ) :=
  polyAffine (s+r) (uncutState s z r)

theorem uncutState_degree {N L s d} (z : Fin N → Poly N L)
    (hz : ∀ j, (z j).totalDegree ≤ d) (r : ℕ) (j) :
    (uncutState s z r j).totalDegree ≤ d+r := by
  induction r generalizing j with
  | zero => simpa [uncutState] using hz j
  | succ r ih => exact polyAffine_degree _ _ _ ih

theorem uncutGate_degree {N L s d} (z : Fin N → Poly N L)
    (hz : ∀ j, (z j).totalDegree ≤ d) (r : ℕ) (j) :
    (uncutGate s z r j).totalDegree ≤ d+r+1 :=
  polyAffine_degree _ _ _ (uncutState_degree z hz r)

def proposedGate {N L} (w : Coord N L → ℝ) (s : ℕ) (z : Fin N → Poly N L)
    (r : ℕ) (j : Fin N) := eval w (uncutGate s z r j)

def blockState {N L} (w : Coord N L → ℝ) (s : ℕ) (z : Fin N → Poly N L)
    (r : ℕ) := run 0 (fun t => weights w (s+t)) (fun j => eval w (z j)) r

def blockGate {N L} (w : Coord N L → ℝ) (s : ℕ) (z : Fin N → Poly N L)
    (r : ℕ) : Vec N := affineStep (weights w (s+r)) (blockState w s z r)

theorem uncutState_eq {N L} (w : Coord N L → ℝ) (s : ℕ) (z : Fin N → Poly N L)
    (r : ℕ) (h : beforeReset (proposedGate w s z) r ∨ beforeReset (blockGate w s z) r) :
    (fun j => eval w (uncutState s z r j)) = blockState w s z r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have ho : beforeReset (proposedGate w s z) r ∨ beforeReset (blockGate w s z) r :=
      h.imp (fun h t ht j => h t (by omega) j) (fun h t ht j => h t (by omega) j)
    have he : ∀ j, proposedGate w s z r j = blockGate w s z r j := by
      intro j
      rw [proposedGate, uncutGate, eval_polyAffine, ih ho, blockGate]
    funext j
    change proposedGate w s z r j = scalarAct 0 (blockGate w s z r j)
    have hpos : 0 < blockGate w s z r j := by
      rcases h with h|h
      · exact (he j) ▸ (h r (by omega) j)
      · exact h r (by omega) j
    rw [he, scalarAct, zero_mul, max_eq_left hpos.le]

theorem proposedGate_eq {N L} (w : Coord N L → ℝ) (s : ℕ) (z : Fin N → Poly N L)
    (r : ℕ) (h : beforeReset (proposedGate w s z) r ∨ beforeReset (blockGate w s z) r) :
    proposedGate w s z r = blockGate w s z r := by
  funext j
  rw [proposedGate, uncutGate, eval_polyAffine, uncutState_eq w s z r h, blockGate]

theorem beforeReset_iff {N L} (w : Coord N L → ℝ) (s : ℕ) (z : Fin N → Poly N L) (r : ℕ) :
    beforeReset (proposedGate w s z) r ↔ beforeReset (blockGate w s z) r := by
  constructor
  · intro h t ht j
    have hp : beforeReset (proposedGate w s z) t := fun k hk j => h k (by omega) j
    rw [← proposedGate_eq w s z t (Or.inl hp)]
    exact h t ht j
  · intro h t ht j
    have hp : beforeReset (blockGate w s z) t := fun k hk j => h k (by omega) j
    rw [proposedGate_eq w s z t (Or.inr hp)]
    exact h t ht j

/-- Two weak signs distinguish negative, zero, and positive. -/
def gatePair (x : ℝ) : Bool × Bool := (bit x, bit (-x))

theorem gatePair_pos_iff {a b : ℝ} (h : gatePair a = gatePair b) : 0 < a ↔ 0 < b := by
  have e := congrArg Prod.snd h
  change decide (0 ≤ -a) = decide (0 ≤ -b) at e
  have hh : (0 ≤ -a) ↔ (0 ≤ -b) := by
    constructor
    · intro ha
      by_contra hb
      simp [ha, hb] at e
    · intro hb
      by_contra ha
      simp [ha, hb] at e
  simpa only [not_le, neg_lt_zero] using not_congr hh

/-- The prefix of the real mask history, including the first reset gate, is fixed by
the two weak signs of each proposed polynomial. No all-histories enumeration here. -/
theorem firstReset_determined {N L} (w w' : Coord N L → ℝ) (s k : ℕ)
    (z : Fin N → Poly N L)
    (h : ∀ t < k, ∀ j, gatePair (proposedGate w s z t j) =
                           gatePair (proposedGate w' s z t j))
    (r : ℕ) (hr : r < k) :
    (beforeReset (blockGate w s z) r ↔ beforeReset (blockGate w' s z) r) ∧
    (beforeReset (blockGate w s z) r → ∀ j, gatePair (blockGate w s z r j) =
                                              gatePair (blockGate w' s z r j)) := by
  have he : beforeReset (proposedGate w s z) r ↔ beforeReset (proposedGate w' s z) r := by
    constructor
    · exact fun a t ht j => (gatePair_pos_iff (h t (by omega) j)).mp (a t ht j)
    · exact fun a t ht j => (gatePair_pos_iff (h t (by omega) j)).mpr (a t ht j)
  have hreal := (beforeReset_iff w s z r).symm.trans (he.trans (beforeReset_iff w' s z r))
  refine ⟨hreal, ?_⟩
  intro a j
  rw [← proposedGate_eq w s z r (Or.inr a), ← proposedGate_eq w' s z r (Or.inr (hreal.mp a))]
  exact h r hr j

/-- Restarts are actual full-network suffixes when the polynomial entry is certified. -/
theorem run_block_eq {N} (W : ℕ → Row N) (y : Vec N) (s r : ℕ) :
    run 0 (fun t => W (s+t)) (run 0 W y s) r = run 0 W y (s+r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change coordAct 0 (affineStep (W (s+r)) _) = coordAct 0 (affineStep (W (s+r)) _)
    rw [ih]
    rfl

theorem blockGate_full {N L} (w : Coord N L → ℝ) (y : Vec N) (s r : ℕ)
    (z : Fin N → Poly N L)
    (hentry : (fun j => eval w (z j)) = run 0 (weights w) y s) :
    blockGate w s z r = affineStep (weights w (s+r)) (run 0 (weights w) y (s+r)) := by
  rw [blockGate, blockState, hentry, run_block_eq]

#print axioms firstReset_determined
end CWL

noncomputable section
open MvPolynomial
namespace CWL

abbrev ResetIndex (K k : ℕ) := Fin K × Fin k × Fin 2 × Bool
abbrev ResetWord (K k : ℕ) := Fin K → Fin k → Fin 2 → Option (Bool × Bool)

/-- One polynomial and its negative suffice at each coordinate, step and sample. -/
def resetPolys {K k L} (z : Fin K → Fin 2 → Poly 2 L) (s : ℕ)
    (a : ResetIndex K k) : Poly 2 L :=
  if a.2.2.2 then -uncutGate s (z a.1) a.2.1.val a.2.2.1
  else uncutGate s (z a.1) a.2.1.val a.2.2.1

def resetDecode {K k} (σ : ResetIndex K k → Bool) : ResetWord K k := by
  classical exact fun i r j =>
    if ∀ t : Fin k, t.val < r.val → ∀ a : Fin 2, σ (i,t,a,true) = false
    then some (σ (i,r,j,false),σ (i,r,j,true)) else none

def realResetWord {K k L} (w : Coord 2 L → ℝ) (z : Fin K → Fin 2 → Poly 2 L)
    (s : ℕ) : ResetWord K k := by
  classical exact fun i r j =>
    if beforeReset (blockGate w s (z i)) r.val
    then some (gatePair (blockGate w s (z i) r.val j)) else none

theorem resetDecode_correct {K k L} (w : Coord 2 L → ℝ) (z : Fin K → Fin 2 → Poly 2 L)
    (s : ℕ) : resetDecode (k:=k) (signs (resetPolys z s) w) = realResetWord w z s := by
  classical
  funext i r j
  have hp (i : Fin K) (t : Fin k) (a : Fin 2) :
      (signs (resetPolys z s) w (i,t,a,true) = false) ↔ 0 < proposedGate w s (z i) t.val a := by
    simp [signs, resetPolys, proposedGate, bit]
  have he : (∀ t : Fin k, t.val < r.val → ∀ a : Fin 2, signs (resetPolys z s) w (i,t,a,true) = false)
      ↔ beforeReset (blockGate w s (z i)) r.val := by
    rw [← beforeReset_iff]
    constructor
    · intro h t ht a
      exact (hp i ⟨t,by omega⟩ a).mp (h ⟨t,by omega⟩ ht a)
    · intro h t ht a
      exact (hp i t a).mpr (h t.val ht a)
  change (if _ then some (_,_) else none) = (if _ then some _ else none)
  by_cases h : beforeReset (blockGate w s (z i)) r.val
  · rw [if_pos (he.mpr h), if_pos h]
    rw [← proposedGate_eq w s (z i) r.val (Or.inr h)]
    simp [gatePair, signs, resetPolys, proposedGate]
  · rw [if_neg (fun a => h (he.mp a)), if_neg h]

def realResetSet {K k L} (z : Fin K → Fin 2 → Poly 2 L) (s : ℕ) : Finset (ResetWord K k) := by
  classical exact Finset.univ.filter fun m => ∃ w, realResetWord w z s = m

/-- One sign-count call covers every first reset of the entire sample and block.
The bound is uniform in the already conditioned entry polynomials. -/
theorem block_first_reset_count (hw : WarrenBound) : ∃ C : ℕ, 0 < C ∧
    ∀ K k L s : ℕ, 0 < K → 0 < k → s+k ≤ L →
    ∀ z : Fin K → Fin 2 → Poly 2 L, (∀ i j, (z i j).totalDegree ≤ s) →
      (realResetSet (k:=k) z s).card ≤ (C*(K*(k*(2*2)))*(L+1))^(C*((L+1)*(2*3))) := by
  classical
  obtain ⟨C,hC,war⟩ := hw
  refine ⟨C,hC,?_⟩
  intro K k L s hK hk hL z hz
  let q : ResetIndex K k → Poly 2 L := resetPolys z s
  have sub : realResetSet (k:=k) z s ⊆ (signSet q).image resetDecode := by
    intro m hm
    obtain ⟨w,hw⟩ : ∃ w, realResetWord w z s = m := by simpa [realResetSet] using hm
    exact Finset.mem_image.mpr ⟨signs q w,signs_mem q w,(resetDecode_correct w z s).trans hw⟩
  have cI : Fintype.card (ResetIndex K k) = K*(k*(2*2)) := by simp [ResetIndex]
  have cP : Fintype.card (Coord 2 L) = (L+1)*(2*3) := by simp [Coord]
  have deg (a : ResetIndex K k) : (q a).totalDegree ≤ L+1 := by
    rcases a with ⟨i,t,j,b⟩
    have hd := uncutGate_degree (s:=s) (z i) (hz i) t.val j
    have h' : (uncutGate s (z i) t.val j).totalDegree ≤ L+1 := hd.trans (by omega)
    cases b <;> simpa [q,resetPolys,MvPolynomial.totalDegree_neg] using h'
  have bound := war (Coord 2 L) (ResetIndex K k) (by rw [cP]; positivity)
    (by rw [cI]; positivity) (L+1) (by omega) q deg
  rw [cI,cP] at bound
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans bound)

#print axioms block_first_reset_count
end CWL

noncomputable section
open MvPolynomial
namespace CWL

/-- For a fixed prefix of binary gate decisions all mask extensions have the same
symbolic state at the end of the prefix. -/
theorem branch_congr_prefix {N L} (α : ℝ) (y : Vec N) (B B' : Mask N L) (s : ℕ)
    (h : ∀ t < s, ∀ j, maskAt B t j = maskAt B' t j) :
    branch α B y s = branch α B' y s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have he := ih (fun t ht j => h t (by omega) j)
    funext j
    simp only [branch, he, h s (by omega) j]

/-- Specialize the polynomial block entry to the original network on a fixed
previous history. The polynomial ignores all later choices of the mask. -/
theorem blockGate_from_prefix {N L} (w : Coord N L → ℝ) (y : Vec N) (B : Mask N L)
    (s r : ℕ) (hs : s ≤ L)
    (h : ∀ t < s, ∀ j, maskAt B t j = maskAt (traceMask 0 w y) t j) :
    blockGate w s (branch 0 B y s) r =
    affineStep (weights w (s+r)) (run 0 (weights w) y (s+r)) := by
  apply blockGate_full
  rw [branch_congr_prefix 0 y B (traceMask 0 w y) s h]
  exact follow_real 0 (by norm_num) _ _ s hs

#print axioms blockGate_from_prefix
end CWL
