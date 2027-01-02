import CWL.PhysicalBlock

/-! Deterministic transport covers ALL surviving samples, including those
before their first reset. Thus neither the first-reset edge nor the block-entry
edge is paid for by K independent choices. -/
noncomputable section
namespace CWL.Geometry
open CWL

structure EdgeTransport {A I H E : Type} {L : ℕ} (geo : A → H) (w : A → Coord 2 L → ℝ)
    (x : I → ℝ) where
  edge : A → ℕ → I → E
  seed : H → I → E
  cell : H → ℕ → E → Mask2 → Option E
  start : ∀ a i, edge a 0 i = seed (geo a) i
  step : ∀ a d, d < L → ∀ i, some (edge a (d+1) i) = cell (geo a) d (edge a d i) (actualGateMask (w a) (inputTwo (x i)) d)

theorem EdgeTransport.prefix_edges {A I H E : Type} {L : ℕ} {geo : A → H} {w : A → Coord 2 L → ℝ}
    {x : I → ℝ} (F : EdgeTransport (E:=E) geo w x) {a b : A} (s : ℕ) (hs : s ≤ L)
    (v : fullHist geo w x s a = fullHist geo w x s b) : F.edge a s = F.edge b s := by
  have g := congrArg (fun h : H × (Fin s→I→Mask2) => h.1) v
  have masks (d : ℕ) (hd : d < s) (i : I) :
      actualGateMask (w a) (inputTwo (x i)) d = actualGateMask (w b) (inputTwo (x i)) d :=
    congrFun (congrFun (congrArg Prod.snd v) ⟨d,hd⟩) i
  have advance (t : ℕ) (ht : t ≤ s) : F.edge a t = F.edge b t := by
    induction t with
    | zero => funext i; rw [F.start,F.start]; exact congrArg (fun h => F.seed h i) g
    | succ t ih =>
      funext i
      apply Option.some.inj
      rw [F.step a t (by omega),F.step b t (by omega),show geo a = geo b from g,congrFun (ih (by omega)) i,masks t (by omega)]
  exact advance s (by omega)

def windowEdges {A I H E : Type} {L} {geo : A → H} {w : A → Coord 2 L → ℝ} {x : I → ℝ}
    (F : EdgeTransport (E:=E) geo w x) (s : ℕ) (a : A) (r : ℕ) (i : I) : Option E :=
  some (F.edge a (s+r) i)

/-- Concrete constructor for the more general StepGeometry. One physical
edge ID table is frozen for every grid point, not just points already reset.
Consequently the known masks alone on as-yet unreset points determine their
next true edge, by the same lookup that handles previously reset points. -/
def stepFromTransport {A I H E : Type} {L K : ℕ} (pid : I → Fin K) {geo : A → H}
    (w : A → Coord 2 L → ℝ) (x : I → ℝ) (F : EdgeTransport (E:=E) geo w x)
    (s r : ℕ) (hdr : s+r < L) (v : StateBook I E r)
    (a₀ : InBook w x s (windowEdges F s) r v)
    (fixedGeo : ∀ a : InBook w x s (windowEdges F s) r v, geo a.val = geo a₀.val)
    (rank : {i // oldIn v i} → ℕ) (forward : (Fin r × Fin 2) → ℕ → Bool)
    (sep : ∀ (a : InBook w x s (windowEdges F s) r v) i j,
      storedLabel v i = storedLabel v j → rank i < rank j →
      seenCoordinate w x s r v a.val i < seenCoordinate w x s r v a.val j)
    (ori : ∀ (a : InBook w x s (windowEdges F s) r v) i j,
      storedLabel v i = storedLabel v j → rank i = rank j → pid i.val < pid j.val →
      if forward (storedLabel v i) (rank i) then seenCoordinate w x s r v a.val i < seenCoordinate w x s r v a.val j
      else seenCoordinate w x s r v a.val j < seenCoordinate w x s r v a.val i)
    (newMask : I → Mask2)
    (newCorrect : ∀ (a : InBook w x s (windowEdges F s) r v) i, ¬ oldIn v i →
      actualGateMask (w a.val) (inputTwo (x i)) (s+r) = newMask i) :
    StepGeometry pid w x s (windowEdges F s) r v := by
  let ids (i : I) := F.edge a₀.val (s+r) i
  have history (a : InBook w x s (windowEdges F s) r v) (i : I) :
      some (F.edge a.val (s+r) i) = v.2 i := congrFun (congrArg Prod.snd a.property) i
  have sameID (a : InBook w x s (windowEdges F s) r v) (i : I) : F.edge a.val (s+r) i = ids i :=
    Option.some.inj ((history a i).trans (history a₀ i).symm)
  let lookup := F.cell (geo a₀.val) (s+r)
  have advance (a : InBook w x s (windowEdges F s) r v) (i : I) :
      windowEdges F s a.val (r+1) i = lookup (ids i) (actualGateMask (w a.val) (inputTwo (x i)) (s+r)) := by
    change some (F.edge a.val ((s+r)+1) i) = _
    rw [F.step _ _ hdr,fixedGeo a,sameID a i]
  refine ⟨rank,forward,sep,ori,newMask,fun i => lookup (ids i) (newMask i),fun i => ids i.val,
    lookup,fun i => (history a₀ i.val).symm,?_,fun a i => advance a i.val⟩
  intro a i hi
  exact ⟨newCorrect a i hi,(advance a i).trans (congrArg (lookup (ids i)) (newCorrect a i hi))⟩

end CWL.Geometry
