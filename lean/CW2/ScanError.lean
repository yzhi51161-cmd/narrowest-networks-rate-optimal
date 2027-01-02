import CW2.ScanPlan

noncomputable section
namespace CW2

theorem tooth_lip (c : ℝ) {r : ℝ} (hr : 0 < r) (p q : ℝ) :
    |tooth c r p-tooth c r q| ≤ |p-q|/r := by
  unfold tooth
  have h := positivePart_nonexpansive (1-|p-c|/r) (1-|q-c|/r)
  rw [show (1-|p-c|/r)-(1-|q-c|/r) = (|q-c|-|p-c|)/r by ring,
    abs_div,abs_of_pos hr,abs_sub_comm |q-c| |p-c|] at h
  have h' := abs_abs_sub_abs_le_abs_sub (p-c) (q-c)
  rw [show (p-c)-(q-c)=p-q by ring] at h'
  exact h.trans (div_le_div_of_nonneg_right h' hr.le)

theorem bitPlane_lip {a off r amp : ℝ} (m : ℕ) (sgn : ℕ→ℝ)
    (hr : 0 < r) (hs : ∀ j < m, |sgn j| ≤ 1) (p q : ℝ) :
    |bitPlane a off r amp m sgn p-bitPlane a off r amp m sgn q|  ≤ 
      ((m:ℝ)*(2*|amp|/r))*|p-q| := by
  unfold bitPlane
  rw [←Finset.sum_sub_distrib]
  calc
    _  ≤  ∑ j ∈ Finset.range m, |amp*sgn j*
      (tooth (edge a j+off) r (p+a/2)-tooth (edge a j+off) r (p-a/2))-
      amp*sgn j*(tooth (edge a j+off) r (q+a/2)-tooth (edge a j+off) r (q-a/2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑ _j ∈ Finset.range m, (2*|amp|/r)*|p-q| := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have h1 := tooth_lip (edge a j+off) hr (p+a/2) (q+a/2)
      have h2 := tooth_lip (edge a j+off) hr (p-a/2) (q-a/2)
      rw [show p+a/2-(q+a/2)=p-q by ring] at h1
      rw [show p-a/2-(q-a/2)=p-q by ring] at h2
      rw [show amp*sgn j*(tooth (edge a j+off) r (p+a/2)-tooth (edge a j+off) r (p-a/2))-
          amp*sgn j*(tooth (edge a j+off) r (q+a/2)-tooth (edge a j+off) r (q-a/2)) =
          amp*sgn j*((tooth (edge a j+off) r (p+a/2)-tooth (edge a j+off) r (q+a/2))-
          (tooth (edge a j+off) r (p-a/2)-tooth (edge a j+off) r (q-a/2))) by ring,
          abs_mul,abs_mul]
      have ht := (abs_sub _ _).trans (add_le_add h1 h2)
      calc
        _  ≤  |amp| * 1*(|p-q|/r+|p-q|/r) := by gcongr; exact hs j hj'
        _ = _ := by ring
    _ = _ := by simp [mul_assoc]

def scannerLip (ps : List ScanSpec) : ℝ :=
  (ps.map fun t => (t.blocks:ℝ)*(2*|t.amp|/t.scale)).sum

theorem scannerLip_nonneg (ps : List ScanSpec) (h : ∀t∈ps, 0 < t.scale) : 0 ≤ scannerLip ps := by
  unfold scannerLip
  apply List.sum_nonneg
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have := h t ht
  positivity

theorem scanner_value_lip (ps : List ScanSpec) (i : ℕ) (p q : ℝ)
    (ha : ∀t∈ps, 0 < t.scale)
    (hs : ∀t∈ps, ∀j < t.blocks, |t.signs i j| ≤ 1) :
    |scannerValue ps 0 i p-scannerValue ps 0 i q| ≤ scannerLip ps*|p-q| := by
  induction ps with
  | nil => simp [scannerValue,scannerLip]
  | cons t ps ih =>
    have h1 := bitPlane_lip (a:=t.scale) (off:=t.offset) (amp:=t.amp)
      t.blocks (t.signs i) (ha t (by simp)) (hs t (by simp)) p q
    have h2 := ih (fun x hx => ha x (by simp [hx])) (fun x hx => hs x (by simp [hx]))
    have he : |t.value 0 i p-t.value 0 i q| ≤ ((t.blocks:ℝ)*(2*|t.amp|/t.scale))*|p-q| := by
      simpa [ScanSpec.value] using h1
    change |t.value 0 i p + scannerValue ps 0 i p - (t.value 0 i q + scannerValue ps 0 i q)| ≤
      ((t.blocks:ℝ)*(2*|t.amp|/t.scale)+scannerLip ps)*|p-q|
    rw [show t.value 0 i p + scannerValue ps 0 i p -
      (t.value 0 i q+scannerValue ps 0 i q) =
      (t.value 0 i p-t.value 0 i q)+(scannerValue ps 0 i p-scannerValue ps 0 i q) by ring]
    exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add he h2)

theorem scanner_value_shrink (ps : List ScanSpec) (γ : ℝ) (i : ℕ) (p : ℝ)
    (hg : 0 < γ) (ha : ∀t∈ps, γ < t.scale)
    (hs : ∀t∈ps, ∀j < t.blocks, |t.signs i j| ≤ 1) :
    |scannerValue ps γ i p-scannerValue ps 0 i p| ≤ scannerLip ps*γ := by
  induction ps with
  | nil => simp [scannerValue,scannerLip]
  | cons t ps ih =>
    have h1 := bitPlane_shrink t.offset t.amp t.blocks (t.signs i) hg
      (ha t (by simp)) (hs t (by simp)) p
    have h2 := ih (fun x hx => ha x (by simp [hx])) (fun x hx => hs x (by simp [hx]))
    have he : |t.value γ i p-t.value 0 i p| ≤ ((t.blocks:ℝ)*(2*|t.amp|/t.scale))*γ := by
      simp only [ScanSpec.value,sub_zero]
      convert h1 using 1 <;> ring
    change |t.value γ i p + scannerValue ps γ i p - (t.value 0 i p + scannerValue ps 0 i p)| ≤
      ((t.blocks:ℝ)*(2*|t.amp|/t.scale)+scannerLip ps)*γ
    rw [show t.value γ i p + scannerValue ps γ i p -
      (t.value 0 i p+scannerValue ps 0 i p) =
      (t.value γ i p-t.value 0 i p)+(scannerValue ps γ i p-scannerValue ps 0 i p) by ring]
    exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add he h2)

end CW2
