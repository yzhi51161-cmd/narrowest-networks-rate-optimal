import CWL.SpineAssembly
import CWL.StagePhysicalRuns
import CWL.SourceAssembly

/-! CoresProof -/



/-! Module: DirectedRuns -/

/-! The true chronological order of run heads is a directed statement,
not merely unordered disjointness of their original-input intervals. -/
noncomputable section
open Set CW4 CWL
namespace CWL.Geometry
open MvPolynomial
variable {σ : Type*} {m n : ℕ}

theorem physical_terminal_runs_directed
    {z : ℝ→V 2} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps)
    (P : SiteMap σ m n) (W : Fin n→PWire σ) (w : σ→ℝ)
    (f : TaggedEdge m n) (rs : List (TaggedEdge m n)) {slot : ℕ→ℕ}
    (A : TagAlignment z ps (f::rs) slot TaggedEdge.origin (fun e => (decodeEdge P W w e).seg))
    (q r : Fin (f::rs).length)
    (hq : q.val∈terminalIndices W w (stageList f rs) rs.length)
    (hr : r.val∈terminalIndices W w (stageList f rs) rs.length)
    (hlt : (stageSeed W w f rs q).origin < (stageSeed W w f rs r).origin) :
    (A.physicalRecord q).hi ≤ (A.physicalRecord (stageHeadIndex W w f rs r)).lo := by
  let t := stageList f rs
  have qr : q.val < r.val := by
    by_contra! h
    exact (not_lt_of_ge (runHead_mono W w t h)) hlt
  have rb := ((terminalIndices_spec W w t rs.length r.val).mp hr).1
  exact A.tag_runs_order T (show q<stageHeadIndex W w f rs r from after_terminal W w t rs.length q.val r.val hq rb qr)

#print axioms physical_terminal_runs_directed
end CWL.Geometry

/-! Module: SortedStackRunBridge -/

/-! Register every physical maximal run of the actual stack by its
deterministic program group ID. The same registered run is used for all
source records of that group. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set MvPolynomial

theorem sorted_stackRunData_of_aligned_cons {L d : ℕ} {w : Coord 2 L→ℝ}
    {orig : ℕ→Set ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace (layerState (weights w) (d+1)) orig 0 1 K ps)
    (hn : NoReturn (layerState (weights w) (d+1)) K)
    (f : TaggedEdge (2*d+1) (2*d+3)) (rs : List (TaggedEdge (2*d+1) (2*d+3)))
    (hst : actualStack w d=f::rs)
    (slot : ℕ→ℕ)
    (A : TagAlignment (layerState (weights w) (d+1)) ps (f::rs) slot TaggedEdge.origin
      (fun e => (decodeEdge (HistAt (globalWire L d) (globalWire L (d+1))
        (globalRows L d) (globalEnds (endpointMask w) d)) (globalWire L (d+1)) w e).seg))
    (ok : ∀ k ≤ rs.length, Ready (HistAt (globalWire L d) (globalWire L (d+1))
      (globalRows L d) (globalEnds (endpointMask w) d)) (globalWire L (d+1)) w (stageList f rs k))
    (nc : ∀ k ≤ rs.length,
      let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds (endpointMask w) d)
      (P (stageList f rs k).a).value w ≠ (P (stageList f rs k).b).value w)
    (join : ∀ k < rs.length,
      let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds (endpointMask w) d)
      (P (stageList f rs k).b).value w = (P (stageList f rs (k+1)).a).value w)
    (first : let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds (endpointMask w) d)
      let ep := globalEnds (endpointMask w) (d+1)
      eval w (ep 0).den ≠ 0 ∧ (ep 0).value w = (P (stageList f rs 0).a).value w)
    (last : let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds (endpointMask w) d)
      let ep := globalEnds (endpointMask w) (d+1)
      eval w (ep 1).den ≠ 0 ∧ (ep 1).value w = (P (stageList f rs rs.length).b).value w) :
    ∃ D : @StackRunData L d w K,
      (∀ i, D.rawDomain i =
        let j := Fin.cast (congrArg List.length hst) i
        orig (A.physicalRecord j).source ∩ Icc (A.physicalRecord j).lo (A.physicalRecord j).hi) ∧
      (∀ e f : @GroupIndex L d w, e.val < f.val → (D.run e).hi ≤ (D.run f).lo) := by
  classical
  let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds (endpointMask w) d)
  let W := globalWire L (d+1)
  let rows := globalRows L (d+1)
  let ep := globalEnds (endpointMask w) (d+1)
  let t := stageList f rs
  let G := @GroupIndex L d w
  let idx (i : Fin (actualStack w d).length) := Fin.cast (congrArg List.length hst) i
  have groupEq (i : Fin (actualStack w d).length) :
      physicalGroup w i = runHead W w t (idx i).val := by
    change listGroup W w (actualStack w d) i.val = _
    exact congrArg (fun l : List (TaggedEdge (2*d+1) (2*d+3)) => listGroup W w l i.val) hst
  have selectTerminal (g : G) : ∃ q : Fin (f::rs).length,
      q.val∈terminalIndices W w t rs.length ∧ (stageSeed W w f rs q).origin=g.val := by
    obtain ⟨i,hi⟩ := g.property
    let j := idx i
    have hj : j.val ≤ rs.length := by
      have hh := j.isLt
      change j.val < rs.length+1 at hh
      omega
    let k := runEnd W w t j.val (rs.length-j.val)
    have hsum : j.val+(rs.length-j.val)=rs.length := by omega
    obtain ⟨_,h₁,h₂,h₃⟩ := runEnd_spec W w t j.val (rs.length-j.val)
    have hkl : k≤rs.length := by
      change k ≤ j.val+(rs.length-j.val) at h₁
      exact h₁.trans_eq hsum
    have hterm : k∈terminalIndices W w t rs.length :=
      (terminalIndices_spec W w t rs.length k).mpr ⟨hkl,by
        rcases h₂ with eq|tr
        · exact Or.inl (eq.trans hsum)
        · exact Or.inr tr⟩
    refine ⟨⟨k,by change k<rs.length+1; omega⟩,hterm,?_⟩
    change runHead W w t k=g.val
    exact h₃.trans ((groupEq i).symm.trans hi)
  let q (g : G) : Fin (f::rs).length := Classical.choose (selectTerminal g)
  have hq (g : G) := Classical.choose_spec (selectTerminal g)
  let a (g : G) := stageHeadIndex W w f rs (q g)
  let S (g : G) := stageSeed W w f rs (q g)
  have bundle (g : G) := terminal_physical_run T hn P W rows ep w f rs A ok nc join first last (q g) (hq g).1
  let R (g : G) := Classical.choose (bundle g)
  have hR (g : G) := Classical.choose_spec (bundle g)
  let run (g : G) : SpineRun w (d+1) g.val K :=
    { tag := S g
      listed := by
        change S g∈seedLayout W w (actualStack w d)
        rw [hst]
        exact stageSeed_listed W w f rs (q g) (hq g).1
      id_eq := (hq g).2
      lo := (A.physicalRecord (a g)).lo
      hi := (A.physicalRecord (q g)).hi
      piece := R g
      included := (hR g).1
      firstValue := by simpa only [physicalCorner,seedAt_asSeed,S] using (hR g).2.1
      lastValue := by simpa only [physicalCorner,seedAt_asSeed,S] using (hR g).2.2.1
      positive := (hR g).2.2.2.1 }
  let raw (i : Fin (actualStack w d).length) :=
    orig (A.physicalRecord (idx i)).source ∩ Icc (A.physicalRecord (idx i)).lo (A.physicalRecord (idx i)).hi
  have hincl : ∀ e : G, ∀ i, physicalGroup w i=e.val → raw i ⊆ (run e).piece.domain := by
    intro e i he
    have h : runHead W w t (idx i).val=(S e).origin :=
      (groupEq i).symm.trans (he.trans (hq e).2.symm)
    exact (hR e).2.2.2.2 (idx i) h
  have hsorted : ∀ e f : G, e.val < f.val → (run e).hi ≤ (run f).lo := by
    intro e g he
    have h : (S e).origin < (S g).origin := by rw [(hq e).2,(hq g).2]; exact he
    exact physical_terminal_runs_directed T P W w f rs A (q e) (q g) (hq e).1 (hq g).1 h
  have hordered : ∀ i j : G, i≠j → (run i).hi≤(run j).lo ∨ (run j).hi≤(run i).lo := by
    intro i j hne
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact Or.inl (hsorted i j h)
    · exact False.elim (hne (Subtype.ext h))
    · exact Or.inr (hsorted j i h)
  exact ⟨{rawDomain := raw, run := run, incl := hincl, ordered := hordered}, ⟨fun _ => rfl,hsorted⟩⟩

#print axioms sorted_stackRunData_of_aligned_cons
end CWL.Geometry

/-! Module: SeedCoresAdapter -/

/-! The real run registry supplies a chronological core for every seed
emitted by the stage program. No restriction to occupied sample groups
is used in forming the full seed list. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

theorem seed_group_exists {L d : ℕ} {w : Coord 2 L→ℝ}
    (f : TaggedEdge (2*d+1) (2*d+3)) (rs : List (TaggedEdge (2*d+1) (2*d+3)))
    (hst : actualStack w d=f::rs) (j : SeedIx w (d+1)) :
    ∃ i : Fin (actualStack w d).length, physicalGroup w i=((layerSeeds w (d+1)).get j).origin := by
  let W := globalWire L (d+1)
  let t := stageList f rs
  let S := (layerSeeds w (d+1)).get j
  have hm : S∈layerSeeds w (d+1) := List.get_mem ..
  change S∈seedLayout W w (actualStack w d) at hm
  rw [hst] at hm
  change S∈(terminalIndices W w t rs.length).map (seedOfRun W w t rs.length) at hm
  obtain ⟨q,hq,hS⟩ := List.mem_map.mp hm
  have hqle := ((terminalIndices_spec W w t rs.length q).mp hq).1
  let l : Fin (f::rs).length := ⟨q,by change q<rs.length+1; omega⟩
  let i := Fin.cast (congrArg List.length hst).symm l
  refine ⟨i,?_⟩
  change listGroup W w (actualStack w d) i.val=S.origin
  calc
    _ = listGroup W w (f::rs) i.val := congrArg (fun l : List (TaggedEdge (2*d+1) (2*d+3)) => listGroup W w l i.val) hst
    _ = S.origin := by rw [←hS]; rfl

theorem group_seed_exists {L d : ℕ} {w : Coord 2 L→ℝ}
    (f : TaggedEdge (2*d+1) (2*d+3)) (rs : List (TaggedEdge (2*d+1) (2*d+3)))
    (hst : actualStack w d=f::rs) (i : Fin (actualStack w d).length) :
    ∃ j : SeedIx w (d+1), ((layerSeeds w (d+1)).get j).origin=physicalGroup w i := by
  let W := globalWire L (d+1)
  let k := Fin.cast (congrArg List.length hst) i
  have hk : k.val≤rs.length := by
    have hh := k.isLt
    change k.val < rs.length+1 at hh
    omega
  obtain ⟨S,hm,hS⟩ := covered_by_layout W w f rs k.val hk
  have hm' : S∈layerSeeds w (d+1) := by
    change S∈seedLayout W w (actualStack w d)
    rw [hst]
    exact hm
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm'
  refine ⟨j,?_⟩
  rw [hj]
  change S.origin=listGroup W w (actualStack w d) i.val
  exact hS.trans (congrArg (fun l : List (TaggedEdge (2*d+1) (2*d+3)) => listGroup W w l i.val) hst).symm

/-- The program's seed order is strict order of origins, not just distinct
origins: terminal heads strictly increase. -/
theorem seed_origin_pairwise {L d : ℕ} {w : Coord 2 L→ℝ}
    (f : TaggedEdge (2*d+1) (2*d+3)) (rs : List (TaggedEdge (2*d+1) (2*d+3)))
    (hst : actualStack w d=f::rs) :
    ((layerSeeds w (d+1)).map NextSeed.origin).Pairwise (·<·) := by
  let W := globalWire L (d+1)
  let t := stageList f rs
  change ((seedLayout W w (actualStack w d)).map NextSeed.origin).Pairwise (·<·)
  rw [hst]
  change (((terminalIndices W w t rs.length).map (seedOfRun W w t rs.length)).map NextSeed.origin).Pairwise (·<·)
  rw [List.map_map]
  apply List.pairwise_map.mpr
  have h : (terminalIndices W w t rs.length).Pairwise (·<·) := List.pairwise_lt_range.filter _
  exact h.imp_of_mem (fun hi hj hij => terminal_head_strict W w t rs.length _ _ hi hj hij)

theorem seed_origin_lt {L d : ℕ} {w : Coord 2 L→ℝ}
    (f : TaggedEdge (2*d+1) (2*d+3)) (rs : List (TaggedEdge (2*d+1) (2*d+3)))
    (hst : actualStack w d=f::rs) {i j : SeedIx w (d+1)} (hij : i<j) :
    ((layerSeeds w (d+1)).get i).origin < ((layerSeeds w (d+1)).get j).origin := by
  have hh := seed_origin_pairwise f rs hst
  have h := List.pairwise_iff_getElem.mp hh i.val j.val (by simpa using i.isLt)
    (by simpa using j.isLt) hij
  simpa only [List.getElem_map,List.get_eq_getElem] using h

/-- An ordered registry of truly occupied *program* run IDs supplies all
seed cores, even those with no retained samples. The good inputs are
served by their actual canonical owner, and that owner cell is defined. -/
theorem seedCores_of_sorted_registry {L d : ℕ} {w : Coord 2 L→ℝ} (hend : DistinctEnds w) (hd : d<L)
    {K : Set ℝ} (G : ℝ→Prop)
    (f : TaggedEdge (2*d+1) (2*d+3)) (rs : List (TaggedEdge (2*d+1) (2*d+3)))
    (hst : actualStack w d=f::rs)
    (D : @StackRunData L d w K)
    (sorted : ∀ e f : @GroupIndex L d w, e.val < f.val → (D.run e).hi ≤ (D.run f).lo)
    (find : ∀ x,G x → ∃ i, certifiedRaw D x i) :
    Nonempty (@SeedCores L (d+1) w K G) ∧ ∀ x,G x → (ownerCell w d x).isSome := by
  let idx (j : SeedIx w (d+1)) : @GroupIndex L d w :=
    ⟨((layerSeeds w (d+1)).get j).origin,seed_group_exists f rs hst j⟩
  refine ⟨⟨{ core := fun j => D.run (idx j), tag_eq := ?_, ordered := ?_, serves := ?_ }⟩,?_⟩
  · intro j
    exact List.inj_on_of_nodup_map (layer_origins_distinct w (d+1))
      (D.run (idx j)).listed (List.get_mem ..) (D.run (idx j)).id_eq
  · intro i j hij
    exact sorted (idx i) (idx j) (seed_origin_lt f rs hst hij)
  · intro x hx
    obtain ⟨i,hm,hi⟩ := find x hx
    obtain ⟨j,hj⟩ := group_seed_exists f rs hst i
    have own := (canonical_owner_of_survivor hend hd x i hi).2
    exact ⟨j,(D.run (idx j)).id_eq.trans (hj.trans own.symm),D.incl _ i hj.symm hm⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := find x hx
    exact (canonical_owner_of_survivor hend hd x i hi).1

#print axioms seed_origin_lt
#print axioms seedCores_of_sorted_registry
end CWL.Geometry

/-! Module: ActualSeedCores -/

/-! The actual next-layer core registry, with all choices derived from
the physically matched stack. The empty symbolic stack is impossible
under distinct true output endpoints. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

theorem _root_.CWL.TagAlignment.cast_record {α : Type} {z : ℝ→V 2} {ps : List Piece}
    {tags tags' : List α} {slot : ℕ→ℕ} {lab : α→ℕ} {seg : α→Wire 2}
    (e : tags=tags') (A : TagAlignment z ps tags slot lab seg) (i : Fin tags.length) :
    (e ▸ A).physicalRecord (Fin.cast (congrArg List.length e) i)=A.physicalRecord i := by
  subst tags'; rfl

theorem positive_seed_cores {L d : ℕ} {w : Coord 2 L→ℝ} (hend : DistinctEnds w) (hd : d<L)
    {orig : ℕ→Set ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace (layerState (weights w) (d+1)) orig 0 1 K ps)
    (hn : NoReturn (layerState (weights w) (d+1)) K)
    (slot : ℕ→ℕ)
    (A : TagAlignment (layerState (weights w) (d+1)) ps (actualStack w d) slot TaggedEdge.origin
      (numericalEdge (HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d)
        (globalEnds (endpointMask w) d)) (globalWire L (d+1)) w))
    (G : ℝ→Prop)
    (find : ∀ x,G x → ∃ i : Fin (actualStack w d).length,
      x ∈ orig (A.physicalRecord i).source ∩ Icc (A.physicalRecord i).lo (A.physicalRecord i).hi ∧
      ((actualStack w d).get i).origin=primitiveID (canonicalOwner w d x)
        (actualGateMask w (inputTwo x) d)) :
    Nonempty (@SeedCores L (d+1) w K G) ∧ ∀ x,G x → (ownerCell w d x).isSome := by
  let st := actualStack w d
  have nonempty : st≠[] := (program_stage_facts w hend d hd).1
  obtain ⟨f,rs,hst⟩ := List.exists_cons_of_ne_nil nonempty
  let A' : TagAlignment (layerState (weights w) (d+1)) ps (f::rs) slot TaggedEdge.origin
      (numericalEdge (HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d)
        (globalEnds (endpointMask w) d)) (globalWire L (d+1)) w) := hst ▸ A
  obtain ⟨ok,nc,join,first,last⟩ := program_cons_facts w hend d hd f rs hst
  obtain ⟨D,hraw,hsorted⟩ := sorted_stackRunData_of_aligned_cons T hn f rs hst slot A' ok nc join first last
  apply seedCores_of_sorted_registry hend hd G f rs hst D hsorted
  intro x hx
  obtain ⟨i,hi,hsource⟩ := find x hx
  refine ⟨i,?_,hsource⟩
  rw [hraw i]
  have hrecord : A'.physicalRecord (Fin.cast (congrArg List.length hst) i)=A.physicalRecord i :=
    TagAlignment.cast_record hst A i
  simpa only [hrecord] using hi

#print axioms positive_seed_cores
end CWL.Geometry

#print axioms CWL.Geometry.SeedPartition.owner_on_surviving_clip
#print axioms CWL.Geometry.lower_from_spines
