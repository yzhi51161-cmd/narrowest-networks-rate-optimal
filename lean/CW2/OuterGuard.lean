import CW2.Teeth

noncomputable section
namespace CW2

/-- Entire exterior of a row is inactive, not merely the endpoint collars.
This permits an arbitrarily large outward detour between two rows. -/
theorem teeth_outer_guard {a off γ p v : ℝ} (m : ℕ) (hg : 0<γ) (hga : γ<a)
    (ho : 3*a/2≤off) (ho' : off≤5*a/2)
    (hp : p≤γ/2 ∨ edge a m-γ/2≤p) (hv : |v|≤a/2+γ/4) :
    (teeth a off (a-γ) m).run (p+v)=0 := by
  have ha : 0≤a := by linarith
  apply teeth_zero_of_all _ _ _ (by linarith)
  intro i hi
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  rcases hp with hlo|hhi
  · have hzero : 0 ≤ edge a i := by unfold edge; positivity
    apply tooth_left (by linarith)
    linarith
  · have he := edge_mono ha (show i+1≤m by omega)
    rw [edge_succ] at he
    apply tooth_right (by linarith)
    linarith

end CW2
