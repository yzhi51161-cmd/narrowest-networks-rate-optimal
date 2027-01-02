import CWL.ExactInputs
import CWL.IncomingFinal
import CWL.ProgramValid
import CWL.SpineAssembly
import CWL.DecodeSnap


/-! One actual seed edge, subdivided at its prescribed symbolic gate cuts,
produces the exact list of physical primitive inputs and endpoint tokens. -/
noncomputable section
open Set CW4 MvPolynomial
namespace CWL.Geometry

theorem list_exists_forallTwo {A B : Type*} (R : A→B→Prop) (ys : List B)
    (h : ∀ y∈ys, ∃ x, R x y) : ∃ xs, List.Forall₂ R xs ys := by
  induction ys with
  | nil => exact ⟨[],.nil⟩
  | cons y ys ih =>
    obtain ⟨x,hx⟩ := h y (by simp)
    obtain ⟨xs,hxs⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨x::xs,.cons hx hxs⟩

theorem forallTwo_left_mem {A B : Type*} {R : A→B→Prop} {xs : List A} {ys : List B}
    (h : List.Forall₂ R xs ys) : ∀ x∈xs, ∃ y∈ys, R x y := by
  induction h with
  | nil => simp
  | @cons x y xs ys he h ih =>
    intro w hw
    rcases List.mem_cons.mp hw with h|h
    · subst w; exact ⟨y,by simp,he⟩
    · obtain ⟨q,hq,heq⟩ := ih w h
      exact ⟨q,by simp [hq],heq⟩

/-- Adjacent pairs of an ordered seed path become an exactly connected
sequence of original-input pieces. -/
theorem prescribed_pairs_connect {E A : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ→E} {H : Set ℝ} (F : A→ℝ) (p : A) (ps : List A)
    (xs : List (PrescribedInput z H))
    (h : List.Forall₂ (fun X pq => X.first=F pq.1 ∧ X.last=F pq.2)
      xs (seedPairs (p::ps))) :
    PrescribedConnects (F p) (F ((p::ps).getLastD p)) xs := by
  induction ps generalizing p xs with
  | nil =>
    cases h
    rfl
  | cons q qs ih =>
    have hPair : seedPairs (p::q::qs) = (p,q)::seedPairs (q::qs) := rfl
    rw [hPair] at h
    cases h with
    | cons h1 ht =>
      have he := ih q _ ht
      change _ ∧ _
      refine ⟨h1.1,?_⟩
      rw [h1.2]
      simpa [List.getLastD_cons] using he

/-- On an actual prescribed subdomain, a sample whose new state avoids
the two endpoints has the exact three-valued gate origin code. The
no-degenerate-state condition implies its old coordinate is strictly
interior to the subsegment, even if parameter plateaus exist. -/
theorem prescribed_pair_origin_at {σ : Type*} {m : ℕ}
    {old : Fin m→PWire σ} {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}
    {u : σ→ℝ} {z : ℝ→V 2} {a b : ℝ} (P : GeoPiece z a b) (e : SeedEdge m)
    (hon : seedOn old rows ends u e e.a) (hon' : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b)
    (F : SeedID m→ℝ)
    (hF : ∀ p∈seedPath old rows ends u e, F p∈P.domain ∧ z (F p)=seedValue old rows ends u p)
    (p q : SeedID m) (hpq : (p,q)∈seedPairs (seedPath old rows ends u e))
    {x : ℝ} (hx : x∈P.domain∩Icc (F p) (F q))
    (hxp : z x≠z (F p)) (hxq : z x≠z (F q)) :
    (makeSeedTag old rows ends u e (p,q)).origin =
      9*e.origin+3*digit ((rows 0).apply u (z x))+digit ((rows 1).apply u (z x)) := by
  obtain ⟨hp,hq⟩ := seedPairs_mem hpq
  obtain ⟨hpu,hpv⟩ := hF p hp
  obtain ⟨hqu,hqv⟩ := hF q hq
  have hle₁ := P.mono hpu hx.1 hx.2.1
  have hle₂ := P.mono hx.1 hqu hx.2.2
  have hne₁ : P.τ (F p)≠P.τ x := by
    intro h
    apply hxp
    rw [P.affine x hx.1,P.affine (F p) hpu,h]
  have hne₂ : P.τ x≠P.τ (F q) := by
    intro h
    apply hxq
    rw [P.affine x hx.1,P.affine (F q) hqu,h]
  have hlt₁ := lt_of_le_of_ne hle₁ hne₁
  have hlt₂ := lt_of_le_of_ne hle₂ hne₂
  have hd : 0 < P.τ (F q)-P.τ (F p) := sub_pos.mpr (hlt₁.trans hlt₂)
  let r := (P.τ x-P.τ (F p))/(P.τ (F q)-P.τ (F p))
  have hr : 0<r ∧ r<1 :=
    ⟨div_pos (sub_pos.mpr hlt₁) hd,(div_lt_one hd).mpr (by linarith)⟩
  have hxint : z x = interp (seedValue old rows ends u p) (seedValue old rows ends u q) r := by
    rw [←hpv,←hqv,P.affine x hx.1,P.affine (F p) hpu,P.affine (F q) hqu]
    funext j
    simp [interp,r,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [hd.ne']
    <;> ring
  have h0 := seedPair_interior_digit e p q hon hon' hne hpq r hr 0
  have h1 := seedPair_interior_digit e p q hon hon' hne hpq r hr 1
  rw [←hxint] at h0 h1
  change 9*e.origin+3*seedTrit old rows ends u p q 0+seedTrit old rows ends u p q 1 = _
  rw [←h0,←h1]

/-- Produce the precise physical input list for a single symbolic seed
edge, with true original-domain clips and endpoint matches for every
incoming symbolic tag. The caller can supply readiness independently
from the finite stage catalogue. -/
theorem exact_seed_edge_inputs {σ : Type*} {m : ℕ}
    {old : Fin m→PWire σ} {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}
    {new : Fin (m+2)→PWire σ} {u : σ→ℝ}
    {z : ℝ→V 2} {a b : ℝ} (P : GeoPiece z a b) (e : SeedEdge m)
    (hA : seedValue old rows ends u e.a=z a)
    (hB : seedValue old rows ends u e.b=z b)
    (hva : seedValid old rows ends u e.a) (hvb : seedValid old rows ends u e.b)
    (hon : seedOn old rows ends u e e.a) (hon' : seedOn old rows ends u e e.b)
    (hne : z a≠z b) (H : Set ℝ) (hi : InjOn z (P.domain \ H)) :
    let g : ℝ→V 2 := fun x j => max ((rows j).apply u (z x)) 0
    let Pmap := HistAt old new rows ends
    ∃ xs : List (PrescribedInput g H), ExactInputs g H a b P.domain xs ∧
      List.Forall₂ (fun X tag =>
        g X.first=(Pmap tag.a).value u ∧ g X.last=(Pmap tag.b).value u ∧
        ∀ x∈X.piece.domain, g x≠g X.first → g x≠g X.last →
          tag.origin=9*e.origin+3*digit ((rows 0).apply u (z x))+digit ((rows 1).apply u (z x)))
        xs (incomingSeedTags old rows ends u e) := by
  intro g Pmap
  have hne' : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b := by
    rw [hA,hB]; exact hne
  obtain ⟨F,hF0,hF1,hFmono,hF,hFtie⟩ :=
    prescribed_seed_pullback P e hA hB hon hon' hne
  let path := seedPath old rows ends u e
  let pairs := seedPairs path
  let tag := makeSeedTag old rows ends u e
  let R : PrescribedInput g H → (SeedID m × SeedID m) → Prop :=
    fun X pq => X.first=F pq.1 ∧ X.last=F pq.2 ∧
      X.piece.domain=P.domain∩Icc X.first X.last ∧
      g X.first=(Pmap (tag pq).a).value u ∧
      g X.last=(Pmap (tag pq).b).value u ∧
      ∀ x∈X.piece.domain, g x≠g X.first → g x≠g X.last →
        (tag pq).origin=9*e.origin+3*digit ((rows 0).apply u (z x))+digit ((rows 1).apply u (z x))
  have each : ∀ pq∈pairs, ∃ X, R X pq := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨hp,hq⟩ := seedPairs_mem hpq
    obtain ⟨Q,C,hQ,hC⟩ := prescribed_piece P e hon hon' hne' F hF hFmono p q hpq H hi
    let X : PrescribedInput g H := ⟨F p,F q,Q,C,hC.symm⟩
    have hp' := (seedPath_valid e hva hvb hon hon') p hp
    have hq' := (seedPath_valid e hva hvb hon hon') q hq
    refine ⟨X,rfl,rfl,hQ,?_,?_,?_⟩
    · funext j
      change max ((rows j).apply u (z (F p))) 0 =
        (gateImage rows (seedAt old rows ends p) (seedMask old rows ends u p q)).value u j
      rw [(hF p hp).2]
      exact (true_pair_masked e p q hon hon' hpq hp' hq' j).1.symm
    · funext j
      change max ((rows j).apply u (z (F q))) 0 =
        (gateImage rows (seedAt old rows ends q) (seedMask old rows ends u p q)).value u j
      rw [(hF q hq).2]
      exact (true_pair_masked e p q hon hon' hpq hp' hq' j).2.symm
    · intro x hx hxp hxq
      exact prescribed_pair_origin_at P e hon hon' hne' F hF p q hpq
        (by rwa [hQ] at hx) (fun he=>hxp (congrArg (fun y i => max ((rows i).apply u y) 0) he))
        (fun he=>hxq (congrArg (fun y i => max ((rows i).apply u y) 0) he))
  obtain ⟨xs,hxs⟩ := list_exists_forallTwo R pairs each
  have hclip : ∀ X∈xs, X.piece.domain=P.domain∩Icc X.first X.last := by
    intro X hX
    obtain ⟨pq,hpq,he⟩ := forallTwo_left_mem hxs X hX
    exact he.2.2.1
  obtain ⟨tail,hpath,hend⟩ := seedPath_ends old rows ends u e
  have hconn' : List.Forall₂ (fun X pq => X.first=F pq.1 ∧ X.last=F pq.2)
      xs (seedPairs (e.a::tail)) := by
    simpa only [pairs,path,hpath] using hxs.imp (fun _ _ he => ⟨he.1,he.2.1⟩)
  have hconn : PrescribedConnects a b xs := by
    have h := prescribed_pairs_connect F e.a tail xs hconn'
    rw [hF0,hend,hF1] at h
    exact h
  refine ⟨xs,exactInputs_of_connected_clips hconn P.ordered P.first P.last hclip,?_⟩
  change List.Forall₂ (fun X tag => g X.first=(Pmap tag.a).value u ∧
    g X.last=(Pmap tag.b).value u ∧
    ∀ x∈X.piece.domain, g x≠g X.first → g x≠g X.last →
      tag.origin=9*e.origin+3*digit ((rows 0).apply u (z x))+digit ((rows 1).apply u (z x))) xs (pairs.map tag)
  rw [List.forall₂_map_right_iff]
  exact hxs.imp (fun _ _ he => he.2.2.2)

#print axioms exact_seed_edge_inputs
end CWL.Geometry


/-! Actual prescribed input binding for one full layer.
Every physical primitive retains the old canonical owner on survivors.
No independently chosen geometry or per-sample transport is introduced. -/
noncomputable section
namespace CWL.Geometry
open CWL CW4 Set

private theorem piece_subset_of_exactInputs {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : ℝ→E} {H K : Set ℝ} {a b : ℝ} {xs : List (PrescribedInput z H)}
    (h : ExactInputs z H a b K xs) :
    ∀ X∈xs, X.piece.domain⊆K := by
  induction h with
  | nil a => simp
  | cons P T ih =>
    intro X hX x hx
    rcases List.mem_cons.mp hX with h|h
    · subst X; exact Or.inl hx
    · exact Or.inr (ih X h hx)

private theorem forallTwo_map_with_mem {A B C : Type*} {R : A→B→Prop}
    {S : A→C→Prop} {xs : List A} {ys : List B}
    (h : List.Forall₂ R xs ys) (f : B→C)
    (hf : ∀ x∈xs,∀ y∈ys,R x y→S x (f y)) :
    List.Forall₂ S xs (ys.map f) := by
  induction h with
  | nil => exact .nil
  | @cons x y xs ys hxy htail ih =>
    exact .cons (hf x (by simp) y (by simp) hxy)
      (ih (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)))

private theorem partition_real_digit (t : ℝ) : ternaryDigit (gateSign t)=digit t := by
  rcases lt_trichotomy t 0 with hn|hz|hp
  · simp [ternaryDigit,gateSign,digit,hn,not_lt_of_ge hn.le]
  · subst t; simp [ternaryDigit,gateSign,digit]
  · simp [ternaryDigit,gateSign,digit,hp,not_lt_of_ge hp.le,ne_of_gt hp]

private theorem partition_primitive_digits {L : ℕ} (w : Coord 2 L→ℝ) (d id : ℕ) (x : ℝ) :
    primitiveID id (actualGateMask w (inputTwo x) d) =
      9*id+3*digit ((globalRows L d 0).apply w (layerState (weights w) d x))+
        digit ((globalRows L d 1).apply w (layerState (weights w) d x)) := by
  simp only [primitiveID,actualGateMask,partition_real_digit,global_row_correct,layerState]

/-- The complete physical list for the actual finite program's next layer,
with pointwise genuine source provenance on all old survivors avoiding the
new primitive endpoints. The number of chronological slots is at most three
per old maximal geometric edge. -/
theorem partition_layer_inputs {L d : ℕ} {w : Coord 2 L→ℝ}
    (P : SpinePrefix w d)
    (Q : @SeedPartition L d w (P.physical.family.retained d) (traceGood P.physical.family))
    (sep : DistinctEnds w) (hd : d<L) :
    let H := spanUnion (erasedInputs P.physical.family.lost d)
    let pmap := HistAt (globalWire L d) (globalWire L (d+1)) (globalRows L d)
      (globalEnds (endpointMask w) d)
    let g := layerState (weights w) (d+1)
    ∃ xs : List (PrescribedInput g H),
      ExactInputs g H 0 1 (P.physical.family.retained d) xs ∧
      xs.length ≤ 3*(layerSeeds w d).length ∧
      List.Forall₂ (fun X tag =>
        Ready pmap (globalWire L (d+1)) w tag ∧
        numericalEdge pmap (globalWire L (d+1)) w tag = GeometricSegment X.piece ∧
        ∀ x∈X.piece.domain, traceGood P.physical.family x →
          g x ≠ g X.first → g x ≠ g X.last →
          tag.origin=primitiveID (canonicalOwner w d x) (actualGateMask w (inputTwo x) d))
        xs (programInput L d (endpointMask w) w (layerSeeds w d)) := by
  dsimp only
  let K := P.physical.family.retained d
  let H := spanUnion (erasedInputs P.physical.family.lost d)
  let old := globalWire L d
  let new := globalWire L (d+1)
  let rows := globalRows L d
  let ends := globalEnds (endpointMask w) d
  let pmap := HistAt old new rows ends
  let z := layerState (weights w) d
  let g : ℝ→V 2 := fun x j => max ((rows j).apply w (z x)) 0
  have gEq : g=layerState (weights w) (d+1) := by
    funext x j
    change max ((globalRows L d j).apply w (layerState (weights w) d x)) 0 =
      layerState (weights w) (d+1) x j
    rw [global_row_correct]
    change max _ 0 = coordAct 0 (affineStep (weights w d) (layerState (weights w) d x)) j
    simp [coordAct,scalarAct]
  rw [← gEq]
  let tags := fun s : NextSeed (2*d+1) =>
    (incomingSeedTags old rows ends w s.asEdge).map IncomingSeedTag.asTag
  let R : PrescribedInput g H→TaggedEdge (2*d+1) (2*d+3)→Prop := fun X tag =>
    Ready pmap new w tag ∧ numericalEdge pmap new w tag = GeometricSegment X.piece ∧
    ∀ x∈X.piece.domain, traceGood P.physical.family x →
      g x ≠ g X.first → g x ≠ g X.last →
      tag.origin=primitiveID (canonicalOwner w d x) (actualGateMask w (inputTwo x) d)
  obtain ⟨_,_,chain⟩ := P.physical.chains d le_rfl
  have hK := chain.ordered
  obtain ⟨valid,connected⟩ := actual_program_invariants w sep d hd.le
  have hlen : (layerSeeds w d).length ≠ 0 := by
    intro hc
    have hn := List.length_eq_zero_iff.mp hc
    rw [hn] at connected
    change (Sum.inl (0:Fin 2) : CornerID (2*d+1))=Sum.inl (1:Fin 2) at connected
    exact (by decide : (0:Fin 2)≠1) (Sum.inl.inj connected)
  have readyGlobal : ∀ t∈programInput L d (endpointMask w) w (layerSeeds w d), Ready pmap new w t :=
    program_input_ready L d _ w _ valid
  have one (i : SeedIx w d) : ∃ xs, ExactInputs g H (Q.lo i) (Q.hi i) (Q.piece i).domain xs ∧
      List.Forall₂ R xs (tags ((layerSeeds w d).get i)) := by
    let s := (layerSeeds w d).get i
    let e := s.asEdge
    have hm : s∈layerSeeds w d := List.get_mem _ _
    have hready := valid s hm
    obtain ⟨hva,hvb,hon,hon'⟩ := seed_valid_pair hready
    have hA : seedValue old rows ends w e.a=z (Q.lo i) := by
      change (seedAt old rows ends (asSeed s.first)).value w=_
      rw [seedAt_asSeed]
      exact (Q.firstValue i).symm
    have hB : seedValue old rows ends w e.b=z (Q.hi i) := by
      change (seedAt old rows ends (asSeed s.last)).value w=_
      rw [seedAt_asSeed]
      exact (Q.lastValue i).symm
    have hi : InjOn z ((Q.piece i).domain \ H) := by
      apply (retained_layer_injective P.physical.family).mono
      intro x hx
      have hx' := hx.1
      rw [Q.clip i] at hx'
      exact ⟨hx'.1,hx.2⟩
    obtain ⟨xs,hx,hf⟩ :=
      exact_seed_edge_inputs (new:=new) (Q.piece i) e hA hB hva hvb hon hon' (Q.moving i) H hi
    refine ⟨xs,hx,?_⟩
    change List.Forall₂ R xs ((incomingSeedTags old rows ends w e).map IncomingSeedTag.asTag)
    apply forallTwo_map_with_mem hf IncomingSeedTag.asTag
    intro X hX it hit ht
    obtain ⟨h1,h2,horig⟩ := ht
    have hR : Ready pmap new w it.asTag := by
      apply readyGlobal
      change it.asTag ∈ (layerSeeds w d).flatMap tags
      exact List.mem_flatMap.mpr ⟨s,hm,List.mem_map.mpr ⟨it,hit,rfl⟩⟩
    refine ⟨hR,?_,?_⟩
    · rw [numericalEdge_endpoints hR]
      change (⟨(pmap it.a).value w,(pmap it.b).value w-(pmap it.a).value w⟩ : Wire 2) =
        ⟨g X.first,g X.last-g X.first⟩
      change g X.first = (pmap it.a).value w at h1
      change g X.last = (pmap it.b).value w at h2
      rw [h1,h2]
    · intro x hxX good hn1 hn2
      have hxLocal := piece_subset_of_exactInputs hx X hX hxX
      have hOwner :
          ((layerSeeds w d).get i).origin=canonicalOwner w d x :=
        SeedPartition.owner_on_surviving_clip P.physical Q hd.le sep i good hxLocal
      have he := horig x hxX hn1 hn2
      rw [partition_primitive_digits,←hOwner]
      exact he
  obtain ⟨xs,hx,hr⟩ := source_partition_concat Q hK.2.1 hK.1 hlen tags R one
  refine ⟨xs,hx,?_,hr⟩
  rw [hr.length_eq]
  exact programInput_length L d _ _ _

#print axioms partition_layer_inputs
end CWL.Geometry
