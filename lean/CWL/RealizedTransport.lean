import CWL.EdgeTransport

/-! Actual traces suffice: the abstract lookup for unused histories and cells
is filled only off the attained range. No transport assumption is needed off
a physically attained cell or beyond the network depth. -/
noncomputable section
namespace CWL.Geometry
open CWL

def EdgeTransport.of_realized {A I H E : Type} {L : ℕ} (geo : A → H)
    (w : A → Coord 2 L → ℝ) (x : I → ℝ) (edge : A → ℕ → I → E)
    (seed : H → I → E) (he : ∀ a i, edge a 0 i = seed (geo a) i)
    (transport : ∀ a b d, d<L → ∀ i j, geo a=geo b → edge a d i=edge b d j →
      actualGateMask (w a) (inputTwo (x i)) d=actualGateMask (w b) (inputTwo (x j)) d →
      edge a (d+1) i=edge b (d+1) j) :
    EdgeTransport (E:=E) geo w x := by
  classical
  let key (p : A × I) (d : ℕ) :=
    (geo p.1,edge p.1 d p.2,actualGateMask (w p.1) (inputTwo (x p.2)) d)
  let cell (h : H) (d : ℕ) (e : E) (m : Mask2) : Option E :=
    if v : ∃ p : A × I, key p d = (h,e,m) then
      some (edge (Classical.choose v).1 (d+1) (Classical.choose v).2) else none
  refine ⟨edge,seed,cell,he,?_⟩
  intro a d hd i
  have v : ∃ p : A × I, key p d = (geo a,edge a d i,actualGateMask (w a) (inputTwo (x i)) d) :=
    ⟨(a,i),rfl⟩
  simp only [cell,dif_pos v,Option.some.injEq]
  have hh := Classical.choose_spec v
  exact transport _ _ d hd i _ (congrArg Prod.fst hh).symm
    (congrArg (fun t => t.2.1) hh).symm (congrArg (fun t => t.2.2) hh).symm

#print axioms EdgeTransport.of_realized
end CWL.Geometry
