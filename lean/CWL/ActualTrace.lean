import CWL.StackAdvanceFamily
import CWL.ArcMerge
import CWL.ProjectedLines

/-! Construct the global physical erasure trace by iterating actual layer
maps; a separate maximal-coalescing lemma bounds the number of pieces. -/
noncomputable section
namespace CWL
open CW4 Set Geometry

def actualRows (W : ℕ → Row 2) (j : ℕ) : Fin 2 → Fin 2 → ℝ :=
  fun i k => W j i (some k)

def actualBias (W : ℕ → Row 2) (j : ℕ) : Fin 2 → ℝ :=
  fun i => W j i none

theorem layerState_succ (W : ℕ → Row 2) (j : ℕ) :
    layerState W (j+1) = fun x => reluTwo (actualRows W j) (actualBias W j) (layerState W j x) := by
  funext x i
  change coordAct 0 (affineStep (W j) (layerState W j x)) i = _
  simp [coordAct,scalarAct,affineStep,Fin.sum_univ_two,reluTwo,gateTwo,actualRows,actualBias,add_assoc]

theorem continuous_layerState (W : ℕ → Row 2) (j : ℕ) :
    Continuous (layerState W j) := by
  induction j with
  | zero =>
    apply continuous_pi
    intro i
    simp only [layerState,run,inputTwo]
    by_cases hi : i = 0
    · simp [hi]; exact continuous_id
    · simp [hi,continuous_const]
  | succ j ih =>
    rw [layerState_succ]
    apply continuous_pi
    intro i
    simp only [reluTwo,gateTwo]
    exact ((continuous_const.add (continuous_const.mul ((continuous_apply 0).comp ih))).add
      (continuous_const.mul ((continuous_apply 1).comp ih))).max continuous_const

def actualCarriers {L : ℕ} (w : Coord 2 L → ℝ) (j : ℕ) : List (Wire 2) :=
  (lineCatalog L j).map (fun p => p.evaluate w)

theorem actualCarriers_length {L : ℕ} (w : Coord 2 L → ℝ) (j : ℕ) :
    (actualCarriers w j).length = 2*j+1 := by simp [actualCarriers,lineCatalog_size]

theorem actualCarriers_cover {L : ℕ} (w : Coord 2 L → ℝ) (j : ℕ) (x : ℝ) :
    Covers (actualCarriers w j) (layerState (weights w) j x) := by
  obtain ⟨p,hp,t,ht⟩ := run_on_catalog w x j
  exact ⟨p.evaluate w,List.mem_map_of_mem hp,t,ht⟩

def oldGatePoint (W : ℕ → Row 2) (j : ℕ) (e : Wire 2) (i : Fin 2) : Vec 2 :=
  let b := gateTwo (actualRows W j) (actualBias W j) e.base i
  let slope := gateTwo (actualRows W j) 0 e.dir i
  e.atParam (-b/slope)

def oldGatePoints (W : ℕ → Row 2) (j : ℕ) (ls : List (Wire 2)) : List (Vec 2) :=
  ls.flatMap (fun e => List.ofFn (oldGatePoint W j e))

theorem oldGatePoints_length (W : ℕ → Row 2) (j : ℕ) (ls : List (Wire 2)) :
    (oldGatePoints W j ls).length = 2*ls.length := by
  induction ls with
  | nil => simp [oldGatePoints]
  | cons e ls ih =>
    simp only [oldGatePoints,List.flatMap_cons,List.length_append,List.length_ofFn,List.length_cons]
    change 2 + (oldGatePoints W j ls).length = _
    omega

/-- New vertices/crossings, point labels, and images of old crossings and
isolated gate cuts. Including extraneous bases or degenerate-projection
points only consumes a finite extra point-event charge. -/
def geometricExceptions {L : ℕ} (w : Coord 2 L → ℝ) (j : ℕ) : Finset (Vec 2) := by
  classical
  let W := weights w
  let old := actualCarriers w j
  let new := actualCarriers w (j+1)
  let next := reluTwo (actualRows W j) (actualBias W j)
  exact ([layerState W (j+1) 0,layerState W (j+1) 1] ++
    (new.map Wire.base) ++ turnCandidates new ++
    ((oldGatePoints W j old ++ turnCandidates old).map next)).toFinset

theorem geometricExceptions_card {L : ℕ} (w : Coord 2 L → ℝ) (j : ℕ) :
    (geometricExceptions w j).card ≤
      (2*j+3)^2 + (2*j+3) + 2 + 2*(2*j+1) + (2*j+1)^2 := by
  classical
  unfold geometricExceptions
  dsimp only
  apply (List.toFinset_card_le _).trans
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,
    oldGatePoints_length,turnCandidates_length,actualCarriers_length]
  have H : 2*(j+1)+1 = 2*j+3 := by omega
  rw [H]
  omega

/-- The actual input chain consists of one monotone piece. -/
theorem initialGeoChain (W : ℕ → Row 2) :
    GeoChain (layerState W 0) 0 1 seg 1 := by
  let P : GeoPiece (layerState W 0) 0 1 := {
    domain := seg
    compact := isCompact_Icc
    ordered := Subset.rfl
    first := by simp [seg]
    last := by simp [seg]
    τ := id
    base := 0
    dir := fun j => if j=0 then 1 else 0
    mono := monotone_id.monotoneOn _
    filled := by
      intro a ha b hb hab t ht
      refine ⟨t,⟨?_,ht⟩,rfl⟩
      exact ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
    affine := by
      intro x hx
      funext i
      by_cases hi : i = 0 <;> simp [layerState,run,inputTwo,hi,Pi.add_apply,Pi.smul_apply] }
  exact .single P

theorem retained_layer_injective {W : ℕ → Row 2} {j C : ℕ} (F : TraceFamily W j C) :
    InjOn (layerState W j) (F.retained j \ spanUnion (erasedInputs F.lost j)) := by
  cases j with
  | zero =>
    intro a ha b hb h
    simpa [layerState,run,inputTwo] using congrFun h (0 : Fin 2)
  | succ j =>
    exact F.injective j (by omega)

theorem actual_state_distinct_ends {L : ℕ} {w : Coord 2 L → ℝ} (h : DistinctEnds w) {j : ℕ} (hj : j ≤ L) :
    layerState (weights w) j 0 ≠ layerState (weights w) j 1 := by
  intro H
  exact h (layerState_eq_output _ hj H)

/-- Explicit one-layer extension, before/maximal coalescence. Its
output includes the actual no-return domain; the old edge bound is the
only geometric enumeration premise. -/
theorem actual_stage {L : ℕ} {w : Coord 2 L → ℝ} {j n : ℕ}
    (F : TraceFamily (weights w) j 100)
    (C : GeoChain (layerState (weights w) j) 0 1 (F.retained j) n)
    (hn : n ≤ (2*j+1)^2+1) :
    ∃ (T : TraceFamily (weights w) (j+1) 100) (m : ℕ),
      GeoChain (layerState (weights w) (j+1)) 0 1 (T.retained (j+1)) m ∧
      NoReturn (layerState (weights w) (j+1)) (T.retained (j+1)) ∧
      (∀ k ≤ j, T.retained k = F.retained k) ∧
      (∀ x, traceGood T x → traceGood F x ∧
        layerState (weights w) (j+1) x ∉ geometricExceptions w j) := by
  let W := weights w
  have hNext := layerState_succ W j
  have hc := continuous_layerState W (j+1)
  rw [hNext] at hc
  obtain ⟨S,m,hO,hN,hm,hG⟩ := C.map_layer
    (actualRows W j) (actualBias W j) hc (retained_layer_injective F)
  have hExists : ∃ S : TraceStack (layerState W (j+1))
      (spanUnion (erasedInputs F.lost j)) 0 1,
      S.original = F.retained j ∧ S.spans.length ≤ 4*n ∧
      GeoChain (layerState W (j+1)) 0 1 S.domain m := by
    rw [hNext]
    exact ⟨S,hO,hN,hG⟩
  obtain ⟨S',hO',hN',hG'⟩ := hExists
  have he := geometricExceptions_card w j
  have hCount := stage_quadratic_budget j (2*j+1) (2*j+3) n
    S'.spans.length (geometricExceptions w j).card le_rfl le_rfl hn hN' (he.trans (by omega))
  obtain ⟨T,hT,hPrev,hGood⟩ := extend_with_stack F S' hO' (geometricExceptions w j) hCount
  exact ⟨T,m,by rw [hT]; exact hG',by rw [hT]; exact S'.simple,hPrev,hGood⟩

/-- The only pending geometric link is the shortening of a no-return affine
chain into its maximal noncollinear pieces. This named predicate is not an axiom. -/
def CoalescePhysical : Prop :=
  ∀ {z : ℝ → Vec 2} {K : Set ℝ} {n : ℕ} (ls : List (Wire 2)),
    GeoChain z 0 1 K n → NoReturn z K → z 0 ≠ z 1 →
    (∀ x ∈ K, Covers ls (z x)) →
    ∃ m ≤ ls.length^2+1, GeoChain z 0 1 K m

/-- Global geometric evidence retained at every depth, rather than an
arbitrary sequence of independent choices of good samples. -/
structure PhysicalTrace {L : ℕ} (w : Coord 2 L → ℝ) (j : ℕ) where
  family : TraceFamily (weights w) j 100
  chains : ∀ k ≤ j, ∃ m ≤ (2*k+1)^2+1,
    GeoChain (layerState (weights w) k) 0 1 (family.retained k) m
  simple : ∀ k ≤ j, NoReturn (layerState (weights w) k) (family.retained k)
  avoids : ∀ k < j, ∀ x, traceGood family x →
    layerState (weights w) (k+1) x ∉ geometricExceptions w k

/-- Iterate genuine layer maps and coalescence. Every state used here is
exactly the canonical two-channel ReLU recurrence. -/
theorem physical_trace_of_coalescence (hcoal : CoalescePhysical)
    {L : ℕ} (w : Coord 2 L → ℝ) (hends : DistinctEnds w) :
    Nonempty (PhysicalTrace w L) := by
  have H (j : ℕ) (hj : j ≤ L) : Nonempty (PhysicalTrace w j) := by
    induction j with
    | zero =>
      refine ⟨{
        family := TraceFamily.zero _ _
        chains := ?_
        simple := ?_
        avoids := by simp
      }⟩
      · intro k hk
        have h : k=0 := by omega
        subst k
        exact ⟨1,by omega,initialGeoChain _⟩
      · intro k hk
        have h : k=0 := by omega
        subst k
        intro a b x ha hb hx hax hxb hab
        have h : a=b := by simpa [layerState,run,inputTwo] using congrFun hab (0 : Fin 2)
        have he : x=a := le_antisymm (h.symm ▸ hxb) hax
        rw [he]
    | succ j ih =>
      obtain ⟨F⟩ := ih (by omega)
      obtain ⟨n,hn,hC⟩ := F.chains j le_rfl
      obtain ⟨T,m,hChain,hSimple,hOld,hGood⟩ := actual_stage F.family hC hn
      obtain ⟨k,hk,hCo⟩ := hcoal (actualCarriers w (j+1)) hChain hSimple
        (actual_state_distinct_ends hends hj) (fun x _ => actualCarriers_cover w _ x)
      refine ⟨{
        family := T
        chains := ?_
        simple := ?_
        avoids := ?_
      }⟩
      · intro d hd
        by_cases he : d=j+1
        · subst d
          exact ⟨k,by simpa [actualCarriers_length] using hk,hCo⟩
        · have hd' : d ≤ j := by omega
          rw [hOld d hd']; exact F.chains d hd'
      · intro d hd
        by_cases he : d=j+1
        · subst d
          exact hSimple
        · have hd' : d ≤ j := by omega
          rw [hOld d hd']; exact F.simple d hd'
      · intro d hd x hx
        by_cases he : d=j
        · subst d
          exact (hGood x hx).2
        · exact F.avoids d (by omega) x (hGood x hx).1
  exact H L le_rfl

theorem actual_trace_of_coalescence (hcoal : CoalescePhysical)
    {L : ℕ} (w : Coord 2 L → ℝ) (hends : DistinctEnds w) :
    Nonempty (TraceFamily (weights w) L 100) := by
  obtain ⟨T⟩ := physical_trace_of_coalescence hcoal w hends
  exact ⟨T.family⟩

#print axioms actual_stage
#print axioms physical_trace_of_coalescence
end CWL
