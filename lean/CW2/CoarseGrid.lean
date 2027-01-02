import Mathlib.Tactic.IntervalCases
import CW2.Polyline

noncomputable section
namespace CW2

theorem widths_append (l r : List Segment) : widths (l++r)=widths l+widths r := by
  induction l with
  | nil => simp [widths]
  | cons a l ih => simp [widths,ih,add_assoc]
theorem rises_append (l r : List Segment) : rises (l++r)=rises l+rises r := by
  induction l with
  | nil => simp [rises]
  | cons a l ih => simp [rises,ih,add_assoc]

/-- Coarse knot data ordered along the horizontal input, irrespective of
the alternating direction of the encoded row. -/
def coarseCore (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) : List Segment :=
  [(a,u i 1-u i 0),(a,u i 2-u i 1),(a,u i 3-u i 2),(a,u i 4-u i 3)]
def coarseGap (u : ℕ→ℕ→ℝ) (i : ℕ) : Segment := (1,u (i+1) 0-u i 4)
def coarsePrefix (a : ℝ) (u : ℕ→ℕ→ℝ) : ℕ→List Segment
  | 0 => []
  | i+1 => coarsePrefix a u i ++ coarseCore a u i ++ [coarseGap u i]
def coarseAll (a : ℝ) (u : ℕ→ℕ→ℝ) (last : ℕ) :=
  coarsePrefix a u last ++ coarseCore a u last

theorem coarseCore_length (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) : (coarseCore a u i).length=4 := rfl
theorem coarsePrefix_length (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) : (coarsePrefix a u i).length=5*i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [coarsePrefix,ih,coarseCore]; omega
theorem coarseAll_length (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) : (coarseAll a u m).length=5*m+4 := by
  simp [coarseAll,coarsePrefix_length,coarseCore_length]

theorem coarseCore_widths (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    widths (coarseCore a u i)=4*a := by simp [coarseCore,widths]; ring
theorem coarseCore_rises (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    rises (coarseCore a u i)=u i 4-u i 0 := by simp [coarseCore,rises]
theorem coarsePrefix_widths (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    widths (coarsePrefix a u i)=(i:ℝ)*(4*a+1) := by
  induction i with
  | zero => simp [coarsePrefix,widths]
  | succ i ih =>
    simp [coarsePrefix,widths_append,ih,coarseCore_widths,coarseGap,widths,Nat.cast_add]
    ring
theorem coarsePrefix_rises (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    rises (coarsePrefix a u i)=u i 0-u 0 0 := by
  induction i with
  | zero => simp [coarsePrefix,rises]
  | succ i ih =>
    simp [coarsePrefix,rises_append,ih,coarseCore_rises,coarseGap,rises]
theorem coarseCore_pos {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    ∀ z ∈ coarseCore a u i, 0<z.1 := by
  intro z hz
  simp [coarseCore] at hz
  rcases hz with h|h|h|h <;> subst z <;> exact ha
theorem coarsePrefix_pos {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    ∀ z ∈ coarsePrefix a u i, 0<z.1 := by
  induction i with
  | zero => simp [coarsePrefix]
  | succ i ih =>
    intro z hz
    simp only [coarsePrefix,List.mem_append,List.mem_singleton] at hz
    rcases hz with (hz|hz)|hz
    · exact ih z hz
    · exact coarseCore_pos ha u i z hz
    · subst z; norm_num [coarseGap]
theorem coarseAll_pos {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (m : ℕ) :
    ∀ z∈coarseAll a u m, 0<z.1 := by
  intro z hz
  rcases List.mem_append.mp hz with hz|hz
  · exact coarsePrefix_pos ha u m z hz
  · exact coarseCore_pos ha u m z hz

theorem coarse_split (a : ℝ) (u : ℕ→ℕ→ℝ) (m i : ℕ) (hi : i≤m) :
    ∃ tail : List Segment, coarseAll a u m=coarsePrefix a u i++coarseCore a u i++tail := by
  induction m with
  | zero => have : i=0 := by omega
            subst i
            exact ⟨[],by simp [coarseAll]⟩
  | succ m ih =>
    by_cases hi' : i=m+1
    · subst i; exact ⟨[],by simp [coarseAll]⟩
    · obtain ⟨tail,ht⟩ := ih (by omega)
      refine ⟨tail++[coarseGap u m]++coarseCore a u (m+1),?_⟩
      simp only [coarseAll,coarsePrefix]
      have ht' : coarsePrefix a u m++coarseCore a u m=coarsePrefix a u i++coarseCore a u i++tail := ht
      rw [ht']; simp [List.append_assoc]

theorem gap_split (a : ℝ) (u : ℕ→ℕ→ℝ) (m i : ℕ) (hi : i<m) :
    ∃ tail : List Segment, coarseAll a u m=
      coarsePrefix a u i++coarseCore a u i++coarseGap u i::tail := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hi' : i=m
    · subst i
      exact ⟨coarseCore a u (m+1),by simp [coarseAll,coarsePrefix,List.append_assoc]⟩
    · obtain ⟨tail,ht⟩ := ih (by omega)
      refine ⟨tail++[coarseGap u m]++coarseCore a u (m+1),?_⟩
      simp only [coarseAll,coarsePrefix]
      have ht' : coarsePrefix a u m++coarseCore a u m=coarsePrefix a u i++coarseCore a u i++coarseGap u i::tail := ht
      rw [ht']; simp [List.append_assoc]

def globalCoarse (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) : HingeSum :=
  polyline 0 (u 0 0) (coarseAll a u m)

theorem globalCoarse_knots (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) :
    (globalCoarse a u m).knots.length=5*(m+1) := by
  simp [globalCoarse,coarseAll_length]; omega

/-- A true local chord formula on all four coarse segments of a row. -/
theorem globalCoarse_core {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (m i k : ℕ)
    (hi : i≤m) (hk : k<4) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    (globalCoarse a u m).run ((i:ℝ)*(4*a+1)+((k:ℝ)+t)*a) =
      (1-t)*u i k+t*u i (k+1) := by
  obtain ⟨tail,he⟩ := coarse_split a u m i hi
  let pre := coarsePrefix a u i++(coarseCore a u i).take k
  let seg : Segment := (a,u i (k+1)-u i k)
  let post := (coarseCore a u i).drop (k+1) ++ tail
  have he' : coarseAll a u m = pre++seg::post := by
    rw [he]
    dsimp only [pre,post,seg]
    interval_cases k <;> simp [coarseCore,List.append_assoc]
  have hop : ∀ w∈pre++seg::post, 0<w.1 := by
    rw [←he']; exact coarseAll_pos ha u m
  have hw : widths pre=(i:ℝ)*(4*a+1)+(k:ℝ)*a := by
    rw [show pre=coarsePrefix a u i++(coarseCore a u i).take k by rfl,widths_append,coarsePrefix_widths]
    interval_cases k <;> simp [coarseCore,widths] <;> ring
  have hv : rises pre=u i k-u 0 0 := by
    rw [show pre=coarsePrefix a u i++(coarseCore a u i).take k by rfl,rises_append,coarsePrefix_rises]
    interval_cases k <;> simp [coarseCore,rises] <;> ring
  have h := polyline_on 0 (u 0 0) ((i:ℝ)*(4*a+1)+((k:ℝ)+t)*a) pre seg post hop
    (by rw [hw]; nlinarith [mul_nonneg ht ha.le]) (by rw [hw]; dsimp [seg]; nlinarith [mul_nonneg (sub_nonneg.mpr ht') ha.le])
  unfold globalCoarse
  rw [he',h,hw,hv]
  dsimp [seg]
  field_simp [ha.ne']
  ring

theorem globalCoarse_gap {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (m i : ℕ)
    (hi : i<m) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    (globalCoarse a u m).run ((i:ℝ)*(4*a+1)+4*a+t) =
      (1-t)*u i 4+t*u (i+1) 0 := by
  obtain ⟨tail,he⟩ := gap_split a u m i hi
  let pre := coarsePrefix a u i++coarseCore a u i
  have hpos : ∀ w∈pre++coarseGap u i::tail, 0<w.1 := by
    rw [←he]; exact coarseAll_pos ha u m
  have hw : widths pre=(i:ℝ)*(4*a+1)+4*a := by simp [pre,widths_append,coarsePrefix_widths,coarseCore_widths]
  have hv : rises pre=u i 4-u 0 0 := by simp [pre,rises_append,coarsePrefix_rises,coarseCore_rises]
  have h := polyline_on 0 (u 0 0) ((i:ℝ)*(4*a+1)+4*a+t) pre (coarseGap u i) tail hpos
    (by rw [hw]; linarith) (by rw [hw]; simp [coarseGap]; linarith)
  unfold globalCoarse
  rw [he,h,hw,hv]
  simp [coarseGap]; ring

end CW2
