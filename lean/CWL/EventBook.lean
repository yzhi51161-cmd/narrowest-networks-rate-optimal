import CWL.HomGates

/-! A layer-local, data-independent, polynomial-size list of all possible
intersection endpoints and split-image endpoints. The two true endpoint
mask histories are conditioned on before this construction. -/
noncomputable section
namespace CWL.Geometry
open MvPolynomial
variable {σ : Type*}

abbrev SeedID (m : ℕ) := Fin 2 ⊕ ((Fin m × Fin m) ⊕ (Fin m × Fin 2))
abbrev EventID (m n : ℕ) := (SeedID m × (Fin 2 → Bool)) ⊕ (Fin n × Fin n)

def seedAt {m} (ws : Fin m → PWire σ) (rows : Fin 2→PRow σ)
    (ends : Fin 2 → HomPoint σ) : SeedID m → HomPoint σ
  | .inl b => ends b
  | .inr (.inl (i,j)) => homOfCross (ws i) (ws j)
  | .inr (.inr (i,j)) => gateCut (rows j) (ws i)

def eventAt {m n} (ws : Fin m → PWire σ) (us : Fin n → PWire σ)
    (rows : Fin 2→PRow σ) (ends : Fin 2 → HomPoint σ) :
    EventID m n → HomPoint σ
  | .inl (id,mask) => gateImage rows (seedAt ws rows ends id) mask
  | .inr (i,j) => homOfCross (us i) (us j)

theorem event_count (m n : ℕ) :
    Fintype.card (EventID m n) = 4*(2+m*m+2*m)+n*n := by
  simp [EventID,SeedID]; ring

theorem event_degree {m n d} {ws : Fin m → PWire σ} {us : Fin n → PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2 → HomPoint σ}
    (h₁ : ∀ j, (ws j).degreeLE d) (h₂ : ∀ j,(us j).degreeLE (d+1))
    (h₃ : ∀ j,(rows j).degreeLE 1) (h₄ : ∀ j,(ends j).degreeLE d)
    (j : EventID m n) : (eventAt ws us rows ends j).degreeLE (3*(d+1)+1) := by
  have hmono : ∀ {p : HomPoint σ} {d e : ℕ}, p.degreeLE d → d ≤ e → p.degreeLE e := by
    intro p d e hd he
    exact ⟨fun i => (hd.1 i).trans he,hd.2.trans he⟩
  rcases j with ⟨seed,mask⟩ | ⟨i,j⟩
  · have hs : (seedAt ws rows ends seed).degreeLE (3*(d+1)) := by
      rcases seed with b | ⟨i,j⟩ | ⟨i,j⟩
      · exact hmono (e := 3*(d+1)) (h₄ b) (by omega)
      · exact hmono (e := 3*(d+1)) (homOfCross_degree (h₁ i) (h₁ j)) (by omega)
      · exact hmono (e := 3*(d+1)) (gateCut_degree (h₃ j) (h₁ i)) (by omega)
    exact hmono (e := 3*(d+1)+1) (gateImage_degree h₃ hs mask) (by omega)
  · exact hmono (homOfCross_degree (h₂ i) (h₂ j)) (by omega)

theorem event_order_degree {m n d} {ws : Fin m → PWire σ} {us : Fin n → PWire σ}
    {rows : Fin 2→PRow σ} {ends : Fin 2 → HomPoint σ}
    (h₁ : ∀ j, (ws j).degreeLE d) (h₂ : ∀ j,(us j).degreeLE (d+1))
    (h₃ : ∀ j,(rows j).degreeLE 1) (h₄ : ∀ j,(ends j).degreeLE d)
    (i j : EventID m n) (coord : Fin 2) :
    (orderTest (eventAt ws us rows ends i) (eventAt ws us rows ends j) coord).totalDegree
        ≤ 12*d+16 := by
  exact (orderTest_degree (event_degree h₁ h₂ h₃ h₄ _) (event_degree h₁ h₂ h₃ h₄ _) _).trans
    (by omega)

#print axioms event_count
#print axioms event_order_degree
end CWL.Geometry
