import CWL.EdgeTransport

/-! Exact semantic geometry interface: promote a common arrangement frame
to edge transport on ALL retained samples; rank data are required only
among samples with a recent reset and only on realizable frames. -/
noncomputable section
namespace CWL.Geometry
open CWL

def EdgeTransport.pull {A B I H E : Type} {L : ℕ} {geo : A → H} {w : A → Coord 2 L → ℝ}
    {x : I → ℝ} (F : EdgeTransport (E:=E) geo w x) (u : B → A) :
    EdgeTransport (E:=E) (fun b => geo (u b)) (fun b => w (u b)) x where
  edge b := F.edge (u b)
  seed := F.seed
  cell := F.cell
  start b := F.start (u b)
  step b := F.step (u b)

abbrev HistGeo {A I H E : Type} {L : ℕ} {geo : A → H} {w : A → Coord 2 L → ℝ} {x : I → ℝ}
    (F : EdgeTransport (E:=E) geo w x) (s r : ℕ) (h : H) (v : StateBook I E r) (a : A) :=
  geo a = h ∧ physicalHistory w x s (windowEdges F s) r a = v

structure LayoutAt {A I H E : Type} {K L : ℕ} (pid : I → Fin K)
    {geo : A → H} {w : A → Coord 2 L → ℝ} {x : I → ℝ}
    (F : EdgeTransport (E:=E) geo w x) (s r : ℕ) (h : H) (v : StateBook I E r) where
  rank : {i // oldIn v i} → ℕ
  forward : (Fin r × Fin 2) → ℕ → Bool
  separate : ∀ a, HistGeo F s r h v a → ∀ i j,
    storedLabel v i = storedLabel v j → rank i < rank j → 
    seenCoordinate w x s r v a i < seenCoordinate w x s r v a j
  oriented : ∀ a, HistGeo F s r h v a → ∀ i j,
    storedLabel v i = storedLabel v j → rank i = rank j → pid i.val < pid j.val → 
    if forward (storedLabel v i) (rank i) then
      seenCoordinate w x s r v a i < seenCoordinate w x s r v a j
    else seenCoordinate w x s r v a j < seenCoordinate w x s r v a i

/-- An arbitrary further restriction of the model family uses the same
physical layout. The geometric side need not know the reset-code alphabet. -/
theorem physical_from_layout {A B I H E : Type} [Fintype I] {K L : ℕ} (pid : I → Fin K)
    (inj : Function.Injective pid) {geo : A → H} {w : A → Coord 2 L → ℝ} {x : I → ℝ}
    (F : EdgeTransport (E:=E) geo w x) (s k : ℕ) (hk : s+k ≤ L)
    (u : B → A)
    (pre : ∀ a b : B, fullHist geo w x s (u a) = fullHist geo w x s (u b))
    (layout : ∀ r < k, ∀ h v, (∃ a, HistGeo F s r h v a) → Nonempty (LayoutAt pid F s r h v))
    (unreset : ∀ r < k, ∀ v : StateBook I E r, ∃ m : I → Mask2,
      ∀ b : InBook (fun b : B=>w (u b)) x s (windowEdges (F.pull u) s) r v, ∀ i,
      ¬ oldIn v i → actualGateMask (w (u b.val)) (inputTwo (x i)) (s+r) = m i) :
    Codes (fun b => fullHist geo w x (s+k) (u b)) ((4*(K+1))^(4*k^2)) := by
  apply codes_end_of_block (fun b => geo (u b)) (fun b => w (u b)) x s k _ pre (windowEdges (F.pull u) s)
  apply physical_block_codes pid inj
  · intro a b; funext i; exact congrArg (fun t : I → E => some (t i)) (F.prefix_edges s (by omega) (pre a b))
  · intro r hr v hv
    obtain ⟨b0,hb⟩ := hv
    let a0 : InBook (fun b=> w (u b)) x s (windowEdges (F.pull u) s) r v := ⟨b0,hb⟩
    have gh (b : B) : geo (u b) = geo (u b0) :=
      congrArg (fun y : H × (Fin s → I → Mask2) => y.1) (pre b b0)
    obtain ⟨p⟩ := layout r hr (geo (u b0)) v ⟨u b0,rfl,hb⟩
    obtain ⟨m,hm⟩ := unreset r hr v
    exact ⟨stepFromTransport pid _ x (F.pull u) s r (by omega) v a0 (fun a=> gh a.val)
      p.rank p.forward
      (fun a => p.separate (u a.val) ⟨gh a.val,a.property⟩)
      (fun a => p.oriented (u a.val) ⟨gh a.val,a.property⟩) m hm⟩

#print axioms physical_from_layout
end CWL.Geometry
