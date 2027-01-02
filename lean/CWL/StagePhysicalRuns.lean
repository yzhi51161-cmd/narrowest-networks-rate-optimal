import CWL.TagRunBridge
import CWL.ProgramBase

/-! For a genuinely replayed tagged stage, each terminal group is realized
by a single physical affine run in the retained original-input domain.
The tag IDs, endpoint tokens and source ownership are those of the numerical
tag stack, not independently chosen geometric witnesses. -/
noncomputable section
open Set CW4 CWL
namespace CWL.Geometry
open MvPolynomial
variable {σ : Type*} {m n : ℕ}

def stageList (f : TaggedEdge m n) (rs : List (TaggedEdge m n)) (k : ℕ) : TaggedEdge m n :=
  (f::rs).getD k f

theorem stageList_get (f : TaggedEdge m n) (rs : List (TaggedEdge m n))
    (i : Fin (f::rs).length) : stageList f rs i.val=(f::rs).get i := by
  simp [stageList,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt]

def stageHeadIndex (W : Fin n→PWire σ) (w : σ→ℝ) (f : TaggedEdge m n)
    (rs : List (TaggedEdge m n)) (q : Fin (f::rs).length) : Fin (f::rs).length :=
  ⟨runHead W w (stageList f rs) q.val,
    (runHead_le W w (stageList f rs) q.val).trans_lt q.isLt⟩

def stageSeed (W : Fin n→PWire σ) (w : σ→ℝ) (f : TaggedEdge m n)
    (rs : List (TaggedEdge m n)) (q : Fin (f::rs).length) : NextSeed n :=
  seedOfRun W w (stageList f rs) rs.length q.val

theorem stageSeed_listed (W : Fin n→PWire σ) (w : σ→ℝ) (f : TaggedEdge m n)
    (rs : List (TaggedEdge m n)) (q : Fin (f::rs).length)
    (hq : q.val∈terminalIndices W w (stageList f rs) rs.length) :
    stageSeed W w f rs q ∈ seedLayout W w (f::rs) :=
  List.mem_map.mpr ⟨q.val,hq,rfl⟩

/-- Actual merged source domain associated with one particular terminal of
the supplied chronological stack. All members having that exact group ID
are included in this same run. -/
theorem terminal_physical_run
    {z : ℝ→V 2} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps) (hn : NoReturn z K)
    (P : SiteMap σ m n) (W : Fin n→PWire σ) (rows : Fin 2→PRow σ)
    (ep : Fin 2→HomPoint σ) (w : σ→ℝ) (f : TaggedEdge m n) (rs : List (TaggedEdge m n))
    {slot : ℕ→ℕ}
    (A : TagAlignment z ps (f::rs) slot TaggedEdge.origin (fun e => (decodeEdge P W w e).seg))
    (ok : ∀ k ≤ rs.length, Ready P W w (stageList f rs k))
    (nc : ∀ k ≤ rs.length,
      (P (stageList f rs k).a).value w ≠ (P (stageList f rs k).b).value w)
    (join : ∀ k < rs.length,
      (P (stageList f rs k).b).value w = (P (stageList f rs (k+1)).a).value w)
    (first : eval w (ep 0).den ≠ 0 ∧ (ep 0).value w = (P (stageList f rs 0).a).value w)
    (last : eval w (ep 1).den ≠ 0 ∧ (ep 1).value w = (P (stageList f rs rs.length).b).value w)
    (q : Fin (f::rs).length)
    (hq : q.val∈terminalIndices W w (stageList f rs) rs.length) :
    let i := stageHeadIndex W w f rs q
    let S := stageSeed W w f rs q
    ∃ R : GeoPiece z (A.physicalRecord i).lo (A.physicalRecord q).hi,
      R.domain⊆K ∧ z (A.physicalRecord i).lo=(seedAt W rows ep (asSeed S.first)).value w ∧
      z (A.physicalRecord q).hi=(seedAt W rows ep (asSeed S.last)).value w ∧
      z (A.physicalRecord i).lo≠z (A.physicalRecord q).hi ∧
      ∀ k : Fin (f::rs).length, runHead W w (stageList f rs) k.val=S.origin →
        orig (A.physicalRecord k).source ∩ Icc (A.physicalRecord k).lo (A.physicalRecord k).hi ⊆ R.domain := by
  let t := stageList f rs
  let i := stageHeadIndex W w f rs q
  let S := stageSeed W w f rs q
  have hiq : i≤q := runHead_le W w t q.val
  have hk (k : Fin (f::rs).length) : k.val≤rs.length := by have hh := k.isLt; change k.val < rs.length+1 at hh; omega
  let line := (W (t i.val).carrier).evaluate w
  have cov (k : Fin (f::rs).length) (hki : i≤k) (hkq : k≤q) :
      (decodeEdge P W w ((f::rs).get k)).seg.atParam 0 ∈ range line.atParam ∧
      (decodeEdge P W w ((f::rs).get k)).seg.atParam 1 ∈ range line.atParam := by
    have he : runHead W w t k.val = i.val :=
      runHead_between W w t k.val q.val hki hkq
    have ho := runHead_mem ok nc join k.val (hk k)
    rw [he] at ho
    rw [←stageList_get f rs k,ready_start (ok k.val (hk k)),ready_stop (ok k.val (hk k))]
    change (P (t k.val).a).value w ∈ range ((W (t i.val).carrier).evaluate w).atParam ∧
      (P (t k.val).b).value w ∈ range ((W (t i.val).carrier).evaluate w).atParam
    rw [ho]
    exact ⟨(ok k.val (hk k)).1.2,(ok k.val (hk k)).2.2⟩
  obtain ⟨R,hR,hK,hmem⟩ := A.tag_run_piece T hn i q hiq line cov
  have hh := (terminalIndices_spec W w t rs.length q.val).mp hq
  have hseed := run_seed_correct (rows:=rows) ok nc join first last hh.1 hh.2
  have firstEq : z (A.physicalRecord i).lo = (P (t i.val).a).value w := by
    rw [A.physical_first,←stageList_get f rs i,ready_start (ok i.val (hk i))]
  have lastEq : z (A.physicalRecord q).hi = (P (t q.val).b).value w := by
    rw [A.physical_last,←stageList_get f rs q,ready_stop (ok q.val (hk q))]
  refine ⟨R,hK,firstEq.trans hseed.1.2.1.symm,lastEq.trans hseed.2.2.1.symm,
    A.tag_run_positive T i q R (hmem i le_rfl hiq),?_⟩
  intro k he
  have hh := (same_group_iff_in_run W w t rs.length q.val k.val hq (hk k)).mp he
  exact hmem k hh.1 hh.2

theorem physical_terminal_runs_order
    {z : ℝ→V 2} {orig : ℕ→Set ℝ} {a b : ℝ} {K : Set ℝ} {ps : List Piece}
    (T : TaggedTrace z orig a b K ps)
    (P : SiteMap σ m n) (W : Fin n→PWire σ) (w : σ→ℝ)
    (f : TaggedEdge m n) (rs : List (TaggedEdge m n))
    {slot : ℕ→ℕ}
    (A : TagAlignment z ps (f::rs) slot TaggedEdge.origin (fun e => (decodeEdge P W w e).seg))
    (q r : Fin (f::rs).length)
    (hq : q.val∈terminalIndices W w (stageList f rs) rs.length)
    (hr : r.val∈terminalIndices W w (stageList f rs) rs.length)
    (hne : (stageSeed W w f rs q).origin ≠ (stageSeed W w f rs r).origin) :
    (A.physicalRecord q).hi ≤ (A.physicalRecord (stageHeadIndex W w f rs r)).lo ∨
    (A.physicalRecord r).hi ≤ (A.physicalRecord (stageHeadIndex W w f rs q)).lo := by
  rcases terminal_runs_separated W w (stageList f rs) rs.length q.val r.val hq hr hne with h|h
  · exact Or.inl (A.tag_runs_order T (show q<stageHeadIndex W w f rs r from h))
  · exact Or.inr (A.tag_runs_order T (show r<stageHeadIndex W w f rs q from h))

#print axioms terminal_physical_run
#print axioms physical_terminal_runs_order
end CWL.Geometry
