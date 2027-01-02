import CWL.SpineAssembly
import CWL.SourceAssembly
import CWL.GoodSourceBinding

/-! PrefixAssembly -/

/-! Stage-to-stage induction data keeps both the original-parameter
partition for the next network layer and all previous surviving IDs. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

theorem layer_ids_nodup {L d : ℕ} (w : Coord 2 L→ℝ) :
    Function.Injective (fun i : SeedIx w d => ((layerSeeds w d).get i).origin) := by
  let xs := layerSeeds w d
  intro i j h
  let a : Fin (xs.map NextSeed.origin).length := ⟨i.val,by simpa [xs] using i.isLt⟩
  let b : Fin (xs.map NextSeed.origin).length := ⟨j.val,by simpa [xs] using j.isLt⟩
  have inj := List.nodup_iff_injective_getElem.mp (layer_origins_distinct w d)
  have eq : a=b := inj (by simpa [a,b,xs,List.getElem_map,List.get_eq_getElem] using h)
  have vals : a.val = b.val := congrArg (fun z : Fin (xs.map NextSeed.origin).length => z.val) eq
  exact Fin.ext vals

def SeedCores.stage {L d : ℕ} {w : Coord 2 L→ℝ} {K : Set ℝ} {G : ℝ→Prop}
    (C : @SeedCores L d w K G) : StageRuns w d K G := by
  let I := Occupied (canonicalOwner w d) G
  have get (e : I) : ∃ i : SeedIx w d, ((layerSeeds w d).get i).origin=e.val := by
    obtain ⟨x,hx,he⟩ := e.property
    obtain ⟨i,hi,hmem⟩ := C.serves x hx
    exact ⟨i,(congrArg NextSeed.origin (C.tag_eq i)).symm.trans (hi.trans he)⟩
  let i (e : I) := Classical.choose (get e)
  have idEq (e : I) : ((layerSeeds w d).get (i e)).origin=e.val := Classical.choose_spec (get e)
  let R (e : I) : SpineRun w d e.val K :=
    { C.core (i e) with id_eq := (C.core (i e)).id_eq.trans (idEq e) }
  refine {run := R, member := ?_, ordered := ?_}
  · intro x hx
    let e : I := ⟨canonicalOwner w d x,x,hx,rfl⟩
    obtain ⟨j,he,hm⟩ := C.serves x hx
    have eq : i e=j := layer_ids_nodup w ((idEq e).trans
      (he.symm.trans (congrArg NextSeed.origin (C.tag_eq j))))
    change x∈(C.core (i e)).piece.domain
    rw [eq];exact hm
  · intro e f ne
    have h : i e≠i f := by
      intro h;apply ne; apply Subtype.ext
      exact (idEq e).symm.trans ((congrArg (fun k : SeedIx w d => ((layerSeeds w d).get k).origin) h).trans (idEq f))
    exact (lt_or_gt_of_ne h).elim (fun a => Or.inl (C.ordered _ _ a))
      (fun a => Or.inr (C.ordered _ _ a))

structure SpinePayload {L j : ℕ} {w : Coord 2 L→ℝ} (P : SpinePrefix w j) where
  count : (layerSeeds w j).length≤(2*j+1)^2+1
  partition : @SeedPartition L j w (P.physical.family.retained j) (traceGood P.physical.family)

def SpinePayload.initial {L : ℕ} (w : Coord 2 L→ℝ) : SpinePayload (SpinePrefix.initial w) where
  count := by simp [layerSeeds]
  partition := {
    lo := fun _=>0
    hi := fun _=>1
    piece := fun _=>inputGeoPiece _
    clip := fun _ => by change seg=seg∩Icc 0 1;exact (inter_self seg).symm
    start := fun _ _=>rfl
    stop := fun _ _=>rfl
    adj := by
      intro i j e
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      omega
    firstValue := by
      intro i
      have p : (layerSeeds w 0).get i=initSeed := by have q := List.get_mem (layerSeeds w 0) i;simpa [layerSeeds] using q
      rw [p];exact (SpineRun.initial w).firstValue
    lastValue := by
      intro i
      have p : (layerSeeds w 0).get i=initSeed := by have q := List.get_mem (layerSeeds w 0) i;simpa [layerSeeds] using q
      rw [p];exact (SpineRun.initial w).lastValue
    moving := fun _=>(SpineRun.initial w).positive
    served := fun x hx=>⟨⟨0,by simp [layerSeeds]⟩,rfl,hx.1⟩ }

/-- Attach a fully realized numeric stage to the prefix. The provider of
a fresh stage need only supply its positive original-time runs and the
same certified samples/source cells, plus its actual small seed count. -/
theorem extend_prefix_payload {L j : ℕ} {w : Coord 2 L→ℝ} (P : SpinePrefix w j)
    (hend : DistinctEnds w) (hj : j<L)
    (T : PhysicalTrace w (j+1))
    (past : ∀ d≤j,T.family.retained d=P.physical.family.retained d)
    (good : ∀ x,traceGood T.family x → traceGood P.physical.family x)
    (C : @SeedCores L (j+1) w (T.family.retained (j+1)) (traceGood T.family))
    (count : (layerSeeds w (j+1)).length≤(2*(j+1)+1)^2+1)
    (nc : ∀ x,traceGood T.family x → (ownerCell w j x).isSome) :
    ∃ Q : SpinePrefix w (j+1),Nonempty (SpinePayload Q) := by
  let Q := P.attach T past good C.stage nc
  obtain ⟨n,_,chain⟩ := T.chains (j+1) le_rfl
  obtain ⟨part⟩ := full_partition C chain.compact (T.simple _ le_rfl)
    chain.ordered.1 chain.ordered.2.1 chain.ordered.2.2 hend hj
  exact ⟨Q,⟨⟨count,part⟩⟩⟩

#print axioms extend_prefix_payload
end CWL.Geometry

/-! PhysicalIteration -/



/-! The prescribed same-family transition, including augmentation by all
first/last visit and retained-record values. The output includes the full
chronological tag-to-raw-source identity for every surviving real input. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

abbrev inputProgram {L : ℕ} (w : Coord 2 L→ℝ) (j : ℕ) :=
  programInput L j (endpointMask w) w (layerSeeds w j)
abbrev localSites {L : ℕ} (w : Coord 2 L→ℝ) (j : ℕ) :=
  HistAt (globalWire L j) (globalWire L (j+1)) (globalRows L j) (globalEnds (endpointMask w) j)
abbrev sourceClass {L : ℕ} (w : Coord 2 L→ℝ) (j : ℕ) (x : ℝ) :=
  primitiveID (canonicalOwner w j x) (actualGateMask w (inputTwo x) j)

structure MatchedInputs {L j : ℕ} {w : Coord 2 L→ℝ} (P : SpinePrefix w j) where
  xs : List (PrescribedInput (layerState (weights w) (j+1)) (spanUnion (erasedInputs P.physical.family.lost j)))
  exactDomains : ExactInputs (layerState (weights w) (j+1)) (spanUnion (erasedInputs P.physical.family.lost j))
    0 1 (P.physical.family.retained j) xs
  numericalMatch : List.Forall₂ (fun X t => Ready (localSites w j) (globalWire L (j+1)) w t ∧
    numericalEdge (localSites w j) (globalWire L (j+1)) w t=GeometricSegment X.piece) xs (inputProgram w j)
  semanticMatch : List.Forall₂ (fun X (t : TaggedEdge (2*j+1) (2*j+3)) =>
    ∀ x∈X.piece.domain, traceGood P.physical.family x →
      layerState (weights w) (j+1) x ≠ layerState (weights w) (j+1) X.first →
      layerState (weights w) (j+1) x ≠ layerState (weights w) (j+1) X.last → t.origin=sourceClass w j x)
    xs (inputProgram w j)

structure AppliedStage {L j : ℕ} {w : Coord 2 L→ℝ} {P : SpinePrefix w j} (inputs : MatchedInputs P) where
  T : PhysicalTrace w (j+1)
  past : ∀ d≤j,T.family.retained d=P.physical.family.retained d
  good : ∀ x,traceGood T.family x → traceGood P.physical.family x
  tags : List Geometry.Piece
  trace : TaggedTrace (layerState (weights w) (j+1)) (prescribedOrigins 0 inputs.xs)
    0 1 (T.family.retained (j+1)) tags
  align : TagAlignment (layerState (weights w) (j+1)) tags (actualStack w j)
    (visitOrigin 1 (inputProgram w j)) TaggedEdge.origin (numericalEdge (localSites w j) (globalWire L (j+1)) w)
  count : (layerSeeds w (j+1)).length≤(2*(j+1)+1)^2+1
  found : ∀ x,traceGood T.family x → ∃ i,
    x∈prescribedOrigins 0 inputs.xs (align.physicalRecord i).source ∩
      Icc (align.physicalRecord i).lo (align.physicalRecord i).hi ∧
    ((actualStack w j).get i).origin=sourceClass w j x

theorem apply_matched_inputs {L j : ℕ} {w : Coord 2 L→ℝ} (hj : j<L) (sep : DistinctEnds w)
    (P : SpinePrefix w j) (A : SpinePayload P) (xs : MatchedInputs P) : Nonempty (AppliedStage xs) := by
  let W := weights w
  let F := P.physical.family
  let z := layerState W (j+1)
  let input := inputProgram w j
  let sites := localSites w j
  let target := globalWire L (j+1)
  have hxl := xs.numericalMatch
  have hp := programInput_length L j (endpointMask w) w (layerSeeds w j)
  have size : xs.xs.length≤4*(layerSeeds w j).length := by
    rw [hxl.length_eq];exact hp.trans (Nat.mul_le_mul_right _ (by decide : 3≤4))
  obtain ⟨F',rs,H,chr,hn,heq,past,hG⟩ :=
    prescribed_trace_stage w j (layerSeeds w j).length F xs.xs xs.exactDomains A.count size
      w input hxl
  have semEq : labeledNumericalStack sites target w (actualStack w j) =
      (movingGeometry (rawGeometry z rs)).map (fun p=>(visitOrigin 1 input p.1,p.2)) := heq
  have ht : ∀x,traceGood F' x → traceGood F x ∧ z x∉geometricExceptions w j :=
    fun x hx => ⟨(hG x hx).1,(hG x hx).2.1⟩
  let T := traceOfTagged hj sep P.physical F' H hn past ht
  obtain ⟨A'⟩ := alignment_of_layer_replay (visitOrigin 1 input) chr semEq
  have count := actual_aligned_seed_count w sep hj H hn (visitOrigin 1 input) _ chr semEq
  refine ⟨{T:=T,past:=past,good:=fun x hx=>(hG x hx).1,tags:=rs,trace:=H,align:=A',count:=count,found:=?_}⟩
  intro x hx
  have hg := hG x hx
  have hm : x∈F'.retained (j+1) := traceGood_retained F' _ le_rfl hx
  have hzero : x≠0 := by
    intro e; apply hg.2.1;rw [e];exact (exception_endpoints w j).1
  have ch' : Chronological (1+xs.xs.length) rs := by rw [hxl.length_eq];exact chr
  exact A'.certified_source xs.xs H ch' input (actualStack w j) (sourceClass w j) (traceGood F)
    xs.semanticMatch hm hg.1 hzero
    (fun r hr eq => hg.2.2.2 (eq.symm ▸ (recordEndpoints_mem hr).1))
    (fun X hX => ⟨fun eq => hg.2.2.1 (eq.symm ▸ (visitEndpoints_mem hX).1),
      fun eq => hg.2.2.1 (eq.symm ▸ (visitEndpoints_mem hX).2)⟩)

#print axioms apply_matched_inputs
end CWL.Geometry
