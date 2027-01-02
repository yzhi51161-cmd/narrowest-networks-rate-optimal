import CWL.OwnerMerge

/-! Deterministic stack replay for an actual chronological plan. Every step
truncates at a vertex / on a single old primitive and then pushes at most
one fresh subinterval. No validity assumption on its cut indices is needed
for the uniqueness of source ownership. -/
noncomputable section
namespace CWL.Geometry
open CW4

theorem Crop.cons {ps qs : List Piece} (p : Piece) (h : Crop ps qs) :
    Crop (p::ps) (p::qs) := by
  cases h with
  | vertex _ b => exact Crop.vertex (p::_) b
  | edge a q b v => exact Crop.edge (p::a) q b v

def cutAt (old : List Piece) (index : ℕ) (t : ℝ) : List Piece :=
  match old,index with
  | [], _ => []
  | p::_,0 => [p.crop t]
  | p::ps,k+1 => p::cutAt ps k t

theorem cutAt_ok (old : List Piece) (index : ℕ) (t : ℝ) :
    Crop old (cutAt old index t) := by
  induction old generalizing index with
  | nil => exact Crop.vertex [] []
  | cons p ps ih =>
    cases index with
    | zero => exact Crop.edge [] p ps t
    | succ j => exact (ih j).cons p

inductive CutSpec
  | keep
  | vertex (i : ℕ)
  | interior (i : ℕ) (t : ℝ)

def cutBy (old : List Piece) (c : CutSpec) : List Piece :=
  match c with
  | .keep => old
  | .vertex i => old.take i
  | .interior i t => cutAt old i t

theorem cutBy_ok (old : List Piece) (c : CutSpec) : Crop old (cutBy old c) := by
  cases c with
  | keep => simpa [cutBy] using Crop.vertex old []
  | vertex i => simpa [cutBy] using Crop.vertex (old.take i) (old.drop i)
  | interior i t => exact cutAt_ok .. 

structure PlanStep where
  cut : CutSpec
  keepNew : Option {p : ℝ×ℝ // p.1 ≤ p.2}

def perform (n : ℕ) (ps : List Piece) (i : PlanStep) : List Piece :=
  match i.keepNew with
  | none => cutBy ps i.cut
  | some p => cutBy ps i.cut ++ [⟨n,p.val.1,p.val.2,p.property⟩]

theorem perform_ok {n ps} (h : Chronological n ps) (i : PlanStep) :
    Chronological (n+1) (perform n ps i) := by
  unfold perform
  split
  · exact h.skip (cutBy_ok ..)
  · exact h.push (cutBy_ok ..) _ _ _

def replay (steps : List PlanStep) (n : ℕ) (ps : List Piece) : List Piece :=
  match steps with
  | [] => ps
  | q::tail => replay tail (n+1) (perform n ps q)

theorem replay_ok (steps : List PlanStep) {n ps} (h : Chronological n ps) :
    Chronological (n+steps.length) (replay steps n ps) := by
  induction steps generalizing n ps with
  | nil => simpa [replay] using h
  | cons q tail ih =>
    simpa [replay,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (perform_ok h q)

theorem replay_source_to_edge (steps : List PlanStep) (d : ℕ→V 2) :
    let ps := replay steps 0 []
    ∀ i : Fin ps.length, edgeBySource ps d (ps[i.val]).source = some (mergedIndex d i.val) :=
  fun i => surviving_edge_id (replay_ok steps Chronological.nil) d i

#print axioms replay_source_to_edge
end CWL.Geometry
