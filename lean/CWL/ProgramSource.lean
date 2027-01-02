import CWL.ProgramValid
import CWL.IncomingFinal

/-! SourceProgram -/

/-! Injectivity is needed only on nonconstant input images.  The first
component of the source identifier identifies the old maximal run and the
remaining two base-three digits identify the unique interior gate cell. -/
noncomputable section
namespace CWL.Geometry
open CW4 MvPolynomial
variable {σ : Type*} {m n L : ℕ}

theorem corner_ne_cut (p : CornerID m) (i : Fin m) (j : Fin 2) :
    asSeed p ≠ cutSeed i j := by
  rcases p with p|⟨a,b⟩ <;> simp [asSeed,cutSeed]

theorem seedPath_tokens_nodup {old : Fin m→PWire σ} {rows : Fin 2→PRow σ}
    {ep : Fin 2→HomPoint σ} {w : σ→ℝ} (S : NextSeed m)
    (hne : seedValue old rows ep w S.asEdge.a ≠ seedValue old rows ep w S.asEdge.b) :
    (seedPath old rows ep w S.asEdge).Nodup := by
  classical
  have hab : S.first≠S.last := by
    intro he; apply hne; change seedValue _ _ _ _ (asSeed S.first)=seedValue _ _ _ _ (asSeed S.last)
    rw [he]
  have hin : asSeed S.first≠asSeed S.last := by
    intro h; apply hne; exact congrArg (seedValue old rows ep w) h
  have cf (j : Fin 2) := corner_ne_cut S.first S.carrier j
  have cl (j : Fin 2) := corner_ne_cut S.last S.carrier j
  have cut : cutSeed S.carrier 0≠cutSeed S.carrier 1 := by simp [cutSeed]
  have cf' (j : Fin 2) := (cf j).symm
  have cl' (j : Fin 2) := (cl j).symm
  unfold seedPath
  split
  · split
    · split <;> simp [NextSeed.asEdge,cf,cl,cf',cl',cut,cut.symm,hin]
    · simp [NextSeed.asEdge,cf,cl,cf',cl',hin]
  · split <;> simp [NextSeed.asEdge,cf,cl,cf',cl',hin]

theorem pair_first_sublist {α : Type*} (xs : List α) :
    ((seedPairs xs).map Prod.fst).Sublist xs := by
  induction xs with
  | nil => simp [seedPairs]
  | cons a xs ih =>
    cases xs with
    | nil => simp [seedPairs]
    | cons b xs => exact List.Sublist.cons₂ _ ih

theorem packed_origin_old {σ : Type*} {m : ℕ}
    {old : Fin m→PWire σ} {rows : Fin 2→PRow σ} {ep : Fin 2→HomPoint σ} {w : σ→ℝ}
    {S : NextSeed m} {q : TaggedEdge m (m+2)}
    (h : q ∈ (incomingSeedTags old rows ep w S.asEdge).map IncomingSeedTag.asTag) :
    q.origin/9=S.origin := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  obtain ⟨ab,_,rfl⟩ := List.mem_map.mp ht
  have h₀ := seedTrit_bound (old:=old) (rows:=rows) (ends:=ep) (u:=w) ab.1 ab.2 0
  have h₁ := seedTrit_bound (old:=old) (rows:=rows) (ends:=ep) (u:=w) ab.1 ab.2 1
  change (9*S.origin+3*seedTrit old rows ep w ab.1 ab.2 0+seedTrit old rows ep w ab.1 ab.2 1)/9=S.origin
  omega

theorem good_origin_bind {A : Type*} {P : SiteMap σ m n} {w : σ→ℝ} (S : List A) (id : A→ℕ)
    (f : A→List (TaggedEdge m n)) (hs : (S.map id).Nodup)
    (h : ∀ a∈S, (goodOrigins P w (f a)).Nodup)
    (h₀ : ∀ a∈S, ∀ q∈f a, q.origin/9=id a) :
    (goodOrigins P w (S.flatMap f)).Nodup := by
  classical
  unfold goodOrigins
  rw [List.filter_flatMap,List.map_flatMap]
  apply List.pairwise_flatMap.mpr
  refine ⟨h,?_⟩
  have hid : S.Pairwise (fun a b => id a ≠ id b) := List.pairwise_map.mp hs
  apply hid.imp_of_mem
  intro a b ha hb hab x hx y hy he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  exact hab ((h₀ a ha p (List.mem_filter.mp hp).1).symm.trans
    ((congrArg (·/9) he).trans (h₀ b hb q (List.mem_filter.mp hq).1)))


theorem positive_pair_time {L d : ℕ} {E : EndpointMask L} {w : Coord 2 L→ℝ}
    (S : NextSeed (2*d+1)) (ok : SeedReady (globalWire L d) (globalRows L d) (globalEnds E d) w S)
    (ab : SeedID (2*d+1) × SeedID (2*d+1))
    (hp : ab∈seedPairs (seedPath (globalWire L d) (globalRows L d) (globalEnds E d) w S.asEdge))
    (hn : Positive (HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds E d)) w
      (makeSeedTag (globalWire L d) (globalRows L d) (globalEnds E d) w S.asEdge ab).asTag) :
    let value := seedValue (globalWire L d) (globalRows L d) (globalEnds E d) w
    let t := seedTime (globalWire L d) (globalRows L d) (globalEnds E d) w S.asEdge
    value S.asEdge.a≠value S.asEdge.b ∧ t ab.1<t ab.2 := by
  let old := globalWire L d
  let rows := globalRows L d
  let ep := globalEnds E d
  let e := S.asEdge
  let v := seedValue old rows ep w
  let time := seedTime old rows ep w e
  rcases ab with ⟨p,q⟩
  obtain ⟨vA,vB,cA,cB⟩ := seed_valid_pair ok
  have vm := seedPath_valid e vA vB cA cB
  obtain ⟨h₁,h₂⟩ := seedPairs_mem hp
  have pair := true_pair_masked e p q cA cB hp (vm _ h₁) (vm _ h₂)
  have pq : v p≠v q := by
    intro eq; apply hn; funext j
    change (gateImage rows (seedAt old rows ep p) (seedMask old rows ep w p q)).value w j =
      (gateImage rows (seedAt old rows ep q) (seedMask old rows ep w p q)).value w j
    rw [(pair j).1,(pair j).2]
    exact congrArg (max · 0) (congrArg ((rows j).apply w) eq)
  have ne : v e.a≠v e.b := by
    intro eq
    have eg (j : Fin 2) : endpointGate old rows ep w e.a j=endpointGate old rows ep w e.b j :=
      congrArg ((rows j).apply w) eq
    have hx (j : Fin 2) : ¬strictCross old rows ep w e j := by
      unfold strictCross; rw [eg]; intro h; rcases h with h|h <;> linarith [h.1,h.2]
    change (p,q)∈seedPairs (seedPath old rows ep w e) at hp
    simp only [seedPath,if_neg (hx 0),if_neg (hx 1),seedPairs,List.mem_singleton,Prod.mk.injEq] at hp
    exact pq ((congrArg v hp.1).trans (eq.trans (congrArg v hp.2).symm))
  have hs := seedPath_sorted e cA cB ne
  refine ⟨ne,(pair_order hs hp).lt_of_ne ?_⟩
  intro eq
  exact pq (((seedPath_points e cA cB ne p h₁).2).trans
    ((congrArg (edgeAt old rows ep w e) eq).trans (seedPath_points e cA cB ne q h₂).2.symm))

theorem one_good_source_nodup {L d : ℕ} {E : EndpointMask L} {w : Coord 2 L→ℝ}
    (S : NextSeed (2*d+1)) (ok : SeedReady (globalWire L d) (globalRows L d) (globalEnds E d) w S) :
    let old := globalWire L d
    let rows := globalRows L d
    let ep := globalEnds E d
    let P := HistAt old (globalWire L (d+1)) rows ep
    (goodOrigins P w ((incomingSeedTags old rows ep w S.asEdge).map IncomingSeedTag.asTag)).Nodup := by
  classical
  intro old rows ep P
  let e := S.asEdge
  let pairs := seedPairs (seedPath old rows ep w e)
  let tag := fun ab => (makeSeedTag old rows ep w e ab).asTag
  let live := pairs.filter (fun ab => decide (Positive P w (tag ab)))
  change ((List.filter _ (List.map IncomingSeedTag.asTag (List.map _ pairs))).map TaggedEdge.origin).Nodup
  rw [List.map_map,List.filter_map,List.map_map]
  change (live.map (fun ab => (tag ab).origin)).Nodup
  by_cases hempty : live=[]
  · simp [hempty]
  · obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil live hempty
    have has (v) (hv : v∈live) := List.mem_filter.mp hv
    have good (v) (hv : v∈live) := positive_pair_time S ok v (has v hv).1 (of_decide_eq_true (has v hv).2)
    have hn := (good s hs).1
    have hraw : pairs.Nodup := List.Nodup.of_map Prod.fst
      ((pair_first_sublist _).nodup (seedPath_tokens_nodup S hn))
    have hd : live.Nodup := hraw.filter _
    apply hd.map_on
    intro a ha b hb heq
    obtain ⟨_,_,cA,cB⟩ := seed_valid_pair ok
    exact source_unique e a b cA cB hn (has a ha).1 (has b hb).1
      (good a ha).2 (good b hb).2 heq

theorem program_good_origins_nodup (w : Coord 2 L→ℝ) (sep : scalarTwo w 0≠scalarTwo w 1)
    (d : ℕ) (hd : d<L) :
    let E := endpointMask w
    let s := layerSeeds w d
    let P := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d) (globalEnds E d)
    (goodOrigins P w (programInput L d E w s)).Nodup := by
  intro E s P
  have hv := (actual_program_invariants w sep d hd.le).1
  have hs : (s.map NextSeed.origin).Nodup := by
    cases d with
    | zero => simp [s,layerSeeds]
    | succ d => exact seed_origins_nodup _ _ _
  exact good_origin_bind s NextSeed.origin _ hs (fun e he => one_good_source_nodup e (hv e he))
    (fun _ _ _ h => packed_origin_old h)

theorem actual_cellTable_survivor (w : Coord 2 L→ℝ) (sep : scalarTwo w 0≠scalarTwo w 1)
    (d : ℕ) (hd : d<L) :
    let st := programStack L d (endpointMask w) w (layerSeeds w d)
    ∀ i : Fin st.length, cellTable w d (st.get i).origin=some (listGroup (globalWire L (d+1)) w st i.val) := by
  intro st
  have ok := (actual_program_invariants w sep d hd.le).1
  have hi := program_input_ready L d (endpointMask w) w (layerSeeds w d) ok
  have sub := positive_origin_subsequence _ [] hi (by simp)
  have nodup : (st.map TaggedEdge.origin).Nodup :=
    sub.nodup (by simpa using program_good_origins_nodup w sep d hd)
  exact owner_of_survivor nodup _

#print axioms actual_cellTable_survivor
end CWL.Geometry
