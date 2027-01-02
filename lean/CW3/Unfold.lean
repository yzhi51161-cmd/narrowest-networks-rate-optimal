import Mathlib

/-! A two-layer, positively homogeneous replacement for the three clips.
Only the occupied half-plane d ≥ 0 is used in the correctness lemmas. -/
noncomputable section
namespace CW3.Unfold

def V (s d : ℝ) := max (2*s-d) 0 - max (-2*s-d) 0
def K (v d : ℝ) := v - max (v-d) 0 + max (-v-d) 0

/-- State is (address,unfolded phase); b is the address of boundary i. -/
def step (G b i : ℝ) (S : ℝ × ℝ) : ℝ × ℝ :=
  let d := i-S.2
  let s := G*(S.1-b)
  let v := V s d
  let k := K v d
  (b+(v+k)/(2*G), i+k)

theorem pos (G b i q r : ℝ) (hg : 0 < G) (hd : 0 ≤ i-r)
    (h : i-r ≤ G*(q-b)) : step G b i (q,r) = (q, 2*i-r) := by
  have hv : V (G*(q-b)) (i-r) = 2*(G*(q-b))-(i-r) := by
    rw [V, max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
  have hk : K (V (G*(q-b)) (i-r)) (i-r) = i-r := by
    rw [hv,K,max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  change (b+(V _ _ + K (V _ _) _)/(2*G), i+K (V _ _) _) = _
  rw [hk,hv]; ext <;> dsimp <;> field_simp <;> ring

theorem neg (G b i q r : ℝ) (hg : 0 < G) (hd : 0 ≤ i-r)
    (h : G*(q-b) ≤ -(i-r)) : step G b i (q,r) = (q,r) := by
  have hv : V (G*(q-b)) (i-r) = 2*(G*(q-b))+(i-r) := by
    rw [V, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hk : K (V (G*(q-b)) (i-r)) (i-r) = -(i-r) := by
    rw [hv,K,max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  change (b+(V _ _ + K (V _ _) _)/(2*G), i+K (V _ _) _) = _
  rw [hk,hv]; ext <;> dsimp <;> field_simp <;> ring

theorem small_v {s d E : ℝ} (hd : 0 ≤ d) (hE : 0 ≤ E)
    (hs : |s| ≤ d/2+E) : |V s d| ≤ 2*E := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  unfold V; apply abs_le.mpr
  rcases le_total 0 (2*s-d) with h|h
  · rw [max_eq_left h,max_eq_right (by linarith)]; constructor <;> linarith
  · rw [max_eq_right h]; rcases le_total 0 (-2*s-d) with h'|h' <;>
      first | (rw [max_eq_left h']; constructor <;> linarith) | (rw [max_eq_right h']; constructor <;> linarith)

theorem abs_K (v : ℝ) {d : ℝ} (hd : 0 ≤ d) : |K v d| ≤ |v| := by
  unfold K
  rcases le_total d v with h|h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith),sub_sub_cancel,add_zero,
      abs_of_nonneg hd,abs_of_nonneg (hd.trans h)]; exact h
  · rw [max_eq_right (by linarith),sub_zero]
    rcases le_total 0 (-v-d) with h'|h'
    · rw [max_eq_left h',show v+(-v-d) = -d by ring,abs_neg,abs_of_nonneg hd,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_right h',add_zero]

theorem bridge (G b i q r E : ℝ) (hg : 0 < G) (hd : 0 ≤ i-r) (he : 0 ≤ E)
    (hs : |G*(q-b)| ≤ (i-r)/2 + G*E) :
    |(step G b i (q,r)).1-b| ≤ 2*E ∧ |(step G b i (q,r)).2-i| ≤ 2*G*E := by
  let d := i-r
  let v := V (G*(q-b)) d
  let k := K v d
  have hv : |v| ≤ 2*(G*E) := small_v hd (mul_nonneg hg.le he) hs
  have hk : |k| ≤ 2*(G*E) := (abs_K v hd).trans hv
  change |(b+(v+k)/(2*G))-b| ≤ 2*E ∧ |(i+k)-i| ≤ 2*G*E
  rw [add_sub_cancel_left,add_sub_cancel_left,abs_div,abs_of_pos (by positivity : 0 < 2*G)]
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    calc |v+k| ≤ |v|+|k| := abs_add_le _ _
         _ ≤ 2*(G*E)+2*(G*E) := add_le_add hv hk
         _ = _ := by ring
  · linarith

def run (G : ℝ) (b : ℕ → ℝ) (S : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => S
  | i+1 => step G (b (i+1)) (i+1) (run G b S i)

/-- Flip at each preceding boundary. -/
def phase : ℕ → ℝ → ℝ
  | 0, u => u
  | i+1, u => 1-phase i u

theorem phase_mem (i : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    phase i u ∈ Set.Icc (0:ℝ) 1 := by
  induction i with
  | zero => exact hu
  | succ i ih => obtain ⟨hl,hh⟩ := ih; constructor <;> simp only [phase] <;> linarith

theorem phase_sub (i : ℕ) (u : ℝ) : phase i (1-u) = 1-phase i u := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [phase,ih]

theorem phase_inv (i : ℕ) (u : ℝ) : phase i (phase i u) = u := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [phase,phase_sub,ih]; ring

theorem prefix_pos (G : ℝ) (b : ℕ → ℝ) (q t : ℝ) (hg : 0 < G)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (j : ℕ)
    (h : ∀ i < j, phase (i+1) t ≤ G*(q-b (i+1))) :
    run G b (q,t) j = (q,(j:ℝ)+phase j t) := by
  induction j with
  | zero => simp [run,phase]
  | succ j ih =>
    rw [run,ih (fun i hi => h i (by omega))]
    have hh := h j (by omega)
    have hd := (phase_mem (j+1) ht).1
    have e : (j:ℝ)+1-((j:ℝ)+phase j t)=phase (j+1) t := by simp [phase]
    rw [pos _ _ _ _ _ hg (by rwa [e]) (by rwa [e])]
    simp only [phase,Nat.cast_add,Nat.cast_one]; congr 1; ring

theorem stationary_tail (G : ℝ) (b : ℕ → ℝ) (S : ℝ×ℝ) (k N : ℕ)
    (hk : k ≤ N) (hg : 0<G) {q r : ℝ} (h : run G b S k = (q,r))
    (hneg : ∀ i, k ≤ i → i < N → 0 ≤ (i:ℝ)+1-r ∧ G*(q-b (i+1)) ≤ -((i:ℝ)+1-r)) :
    run G b S N = (q,r) := by
  induction N, hk using Nat.le_induction with
  | base => exact h
  | succ N hN ih =>
    rw [run,ih (fun i hi1 hi2 => hneg i hi1 (by omega))]
    obtain ⟨h1,h2⟩ := hneg N hN (by omega)
    exact neg _ _ _ _ _ hg h1 h2

/-- Good-row interface: the address stays fixed, while the unfolded phase is j+u. -/
theorem main_row (G : ℝ) (b : ℕ → ℝ) {q u : ℝ} (j N : ℕ) (hj : j ≤ N)
    (hg : 0<G) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hlo : ∀ i < j, (j:ℝ) - (i+1) + u ≤ G*(q-b (i+1)))
    (hup : ∀ i, j ≤ i → i < N → G*(q-b (i+1)) ≤ (j:ℝ)+u-((i:ℝ)+1)) :
    run G b (q,phase j u) N = (q,(j:ℝ)+u) := by
  have hpre : ∀ i<j, phase (i+1) (phase j u) ≤ G*(q-b (i+1)) := by
    intro i hi
    apply le_trans _ (hlo i hi)
    by_cases H : j=i+1
    · subst j; rw [phase_inv]; simp
    · have H' : (i:ℝ)+2 ≤ (j:ℝ) := by exact_mod_cast (by omega : i+2 ≤ j)
      have ht := (phase_mem (i+1) (phase_mem j hu)).2
      linarith [hu.1]
  have h0 := prefix_pos G b q (phase j u) hg (phase_mem j hu) j hpre
  rw [phase_inv] at h0
  apply stationary_tail G b _ j N hj hg h0
  intro i hi hi'
  have hij : (j:ℝ) ≤ i := by exact_mod_cast hi
  exact ⟨by linarith [hu.2], by linarith [hup i hi hi']⟩

/-- Collar at boundary j+1. The separated earlier boundaries reflect as usual.
The boundary block clamps the two errors, and all later blocks are stationary. -/
theorem transition (G : ℝ) (b : ℕ → ℝ) {q t E : ℝ} (j N : ℕ) (hj : j+1 ≤ N)
    (hg : 0<G) (he : 0≤E) (ht : t ∈ Set.Icc (0:ℝ) 1) (hsmall : 2*G*E ≤ 1)
    (hlo : ∀ i < j, 1 ≤ G*(q-b (i+1)))
    (hcen : |G*(q-b (j+1))| ≤ phase (j+1) t / 2+G*E)
    (hhi : ∀ i, j+1 ≤ i → i < N →
       ((i:ℝ)-(j:ℝ)) + 4*G*E ≤ G*(b (i+1)-b (j+1))) :
    |(run G b (q,t) N).1-b (j+1)| ≤ 2*E ∧ |(run G b (q,t) N).2-((j:ℝ)+1)| ≤ 2*G*E := by
  have hp := prefix_pos G b q t hg ht j (fun i hi => ((phase_mem (i+1) ht).2.trans (hlo i hi)))
  let r := (j:ℝ)+phase j t
  have ed : (j:ℝ)+1-r = phase (j+1) t := by dsimp [r,phase]; ring
  have hcen' := bridge G (b (j+1)) ((j:ℝ)+1) q r E hg (by rw [ed]; exact (phase_mem (j+1) ht).1) he (by rwa [ed])
  let A := step G (b (j+1)) ((j:ℝ)+1) (q,r)
  have hA : run G b (q,t) (j+1) = (A.1,A.2) := by rw [run,hp]
  change |A.1-b (j+1)| ≤ 2*E ∧ |A.2-((j:ℝ)+1)| ≤ 2*G*E at hcen'
  rw [stationary_tail G b (q,t) (j+1) N hj hg hA (by
    intro i hji hin
    have hu := (abs_le.mp hcen'.1).2
    obtain ⟨hrl,hru⟩ := abs_le.mp hcen'.2
    have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast hji
    have gg := mul_le_mul_of_nonneg_left hu hg.le
    have hh' := hhi i hji hin
    constructor <;> linarith)]
  exact hcen'

end CW3.Unfold
