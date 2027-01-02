import CW2.Table
import CW2.RowSpline
import CW2.SmoothBall

noncomputable section
namespace CW2.Physical
open Set Dyadic

def left (P : ℝ) (i : ℕ) := (i:ℝ)*(P+1)
def phase (P : ℝ) (i : ℕ) (p : ℝ) := if Table.forward i then p else P-p
def physical (P D : ℝ) (i : ℕ) (p : ℝ) := (left P i+phase P i p)/D
def sample (f : ℝ→ℝ) (P D : ℝ) (i k : ℕ) := f (physical P D i k)

@[simp] theorem phase_invol (P : ℝ) (i : ℕ) (p : ℝ) :
    phase P i (phase P i p)=p := by
  unfold phase; split <;> simp_all

theorem phase_range {P p : ℝ} (i : ℕ) (hp : 0≤p) (hp' : p≤P) :
    0≤phase P i p ∧ phase P i p≤P := by
  unfold phase; split <;> constructor <;> linarith

theorem cover (m : ℕ) (hm : 0<m) {p : ℝ} (h₀ : 0≤p) (h₁ : p≤m) :
    ∃ i : ℕ, i<m ∧ (i:ℝ)≤p ∧ p≤(i:ℝ)+1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm' : (m:ℝ)≤p
    · exact ⟨m,by omega,hm',by exact_mod_cast h₁⟩
    · have hpos : 0<m := by
        by_contra! hh
        have : m=0 := by omega
        subst m; simp_all
      obtain ⟨i,b,c,d⟩ := ih hpos (le_of_lt (lt_of_not_ge hm'))
      exact ⟨i,by omega,c,d⟩

theorem physical_mem {P D p : ℝ} (i : ℕ) (hD : 0<D) (h₀ : 0≤left P i)
    (h₁ : left P i+P≤D) (hp : 0≤p) (hp' : p≤P) : physical P D i p ∈ interval := by
  have h := phase_range i hp hp'
  exact ⟨div_nonneg (by linarith [h.1]) hD.le,(div_le_one hD).mpr (by linarith [h.2])⟩

theorem core_error {f : ℝ→ℝ} (hf : InBall f) (R i : ℕ) (D : ℝ)
    (hD : 0<D) (h₁ : left (4*2^R) i+4*2^R≤D) (p : ℝ) (hp : 0≤p)
    (hp' : p≤4*(2:ℝ)^R) :
    |rowSpline ((1/D)^2) R 0 (sample f (4*2^R) D i) p -
        f (physical (4*2^R) D i p)| ≤ (5197/18432:ℝ)*(1/D)^2 := by
  let P : ℝ := 4*2^R
  have h₀ : 0≤left P i := by unfold left P; positivity
  let a := physical P D i 0
  let s := if Table.forward i then 1/D else -(1/D)
  have he (z : ℝ) : a+s*z=physical P D i z := by
    dsimp [a,s,physical,phase]
    split <;> ring
  have hdom : ∀ k ≤ 4*2^R, grid a s k ∈ interval := by
    intro k hk
    change a+s*(k:ℝ)∈interval
    rw [he]
    exact physical_mem i hD h₀ h₁ (Nat.cast_nonneg k) (by dsimp [P]; exact_mod_cast hk)
  obtain ⟨k,hk,hl,hu⟩ := cover (4*2^R) (by positivity) hp (by exact_mod_cast hp')
  have hloc := ball_row_error hf a s R hdom hk (t:=p-k) (by linarith) (by linarith)
  have hsq : s^2=(1/D)^2 := by dsimp [s]; split <;> ring
  have hsample : (fun k => f (grid a s k))=sample f P D i := by
    funext k; unfold grid sample; rw [he]
  have hr := rowSpline_cell ((1/D)^2) R 0 (sample f P D i) hk (t:=p-k)
    (by linarith) (by linarith)
  rw [hsq,hsample,←hr,he] at hloc
  simpa [P] using hloc

end CW2.Physical
