import CW2.CoarseGrid

noncomputable section
namespace CW2

/-- Coarse knot data ordered along the horizontal input, irrespective of
the alternating direction of the encoded row. -/
def coarse2Core (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) : List Segment :=
  [(a,u i 1-u i 0),(a,u i 2-u i 1)]
def coarse2Gap (u : ℕ→ℕ→ℝ) (i : ℕ) : Segment := (1,u (i+1) 0-u i 2)
def coarse2Prefix (a : ℝ) (u : ℕ→ℕ→ℝ) : ℕ→List Segment
  | 0 => []
  | i+1 => coarse2Prefix a u i ++ coarse2Core a u i ++ [coarse2Gap u i]
def coarse2All (a : ℝ) (u : ℕ→ℕ→ℝ) (last : ℕ) :=
  coarse2Prefix a u last ++ coarse2Core a u last

theorem coarse2Core_length (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) : (coarse2Core a u i).length=2 := rfl
theorem coarse2Prefix_length (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) : (coarse2Prefix a u i).length=3*i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [coarse2Prefix,ih,coarse2Core]; omega
theorem coarse2All_length (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) : (coarse2All a u m).length=3*m+2 := by
  simp [coarse2All,coarse2Prefix_length,coarse2Core_length]

theorem coarse2Core_widths (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    widths (coarse2Core a u i)=2*a := by simp [coarse2Core,widths]; ring
theorem coarse2Core_rises (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    rises (coarse2Core a u i)=u i 2-u i 0 := by simp [coarse2Core,rises]
theorem coarse2Prefix_widths (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    widths (coarse2Prefix a u i)=(i:ℝ)*(2*a+1) := by
  induction i with
  | zero => simp [coarse2Prefix,widths]
  | succ i ih =>
    simp [coarse2Prefix,widths_append,ih,coarse2Core_widths,coarse2Gap,widths,Nat.cast_add]
    ring
theorem coarse2Prefix_rises (a : ℝ) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    rises (coarse2Prefix a u i)=u i 0-u 0 0 := by
  induction i with
  | zero => simp [coarse2Prefix,rises]
  | succ i ih =>
    simp [coarse2Prefix,rises_append,ih,coarse2Core_rises,coarse2Gap,rises]
theorem coarse2Core_pos {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    ∀ z ∈ coarse2Core a u i, 0<z.1 := by
  intro z hz
  simp [coarse2Core] at hz
  rcases hz with h|h <;> subst z <;> exact ha
theorem coarse2Prefix_pos {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (i : ℕ) :
    ∀ z ∈ coarse2Prefix a u i, 0<z.1 := by
  induction i with
  | zero => simp [coarse2Prefix]
  | succ i ih =>
    intro z hz
    simp only [coarse2Prefix,List.mem_append,List.mem_singleton] at hz
    rcases hz with (hz|hz)|hz
    · exact ih z hz
    · exact coarse2Core_pos ha u i z hz
    · subst z; norm_num [coarse2Gap]
theorem coarse2All_pos {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (m : ℕ) :
    ∀ z∈coarse2All a u m, 0<z.1 := by
  intro z hz
  rcases List.mem_append.mp hz with hz|hz
  · exact coarse2Prefix_pos ha u m z hz
  · exact coarse2Core_pos ha u m z hz

theorem coarse2_split (a : ℝ) (u : ℕ→ℕ→ℝ) (m i : ℕ) (hi : i≤m) :
    ∃ tail : List Segment, coarse2All a u m=coarse2Prefix a u i++coarse2Core a u i++tail := by
  induction m with
  | zero => have : i=0 := by omega
            subst i
            exact ⟨[],by simp [coarse2All]⟩
  | succ m ih =>
    by_cases hi' : i=m+1
    · subst i; exact ⟨[],by simp [coarse2All]⟩
    · obtain ⟨tail,ht⟩ := ih (by omega)
      refine ⟨tail++[coarse2Gap u m]++coarse2Core a u (m+1),?_⟩
      simp only [coarse2All,coarse2Prefix]
      have ht' : coarse2Prefix a u m++coarse2Core a u m=coarse2Prefix a u i++coarse2Core a u i++tail := ht
      rw [ht']; simp [List.append_assoc]

theorem gap2_split (a : ℝ) (u : ℕ→ℕ→ℝ) (m i : ℕ) (hi : i<m) :
    ∃ tail : List Segment, coarse2All a u m=
      coarse2Prefix a u i++coarse2Core a u i++coarse2Gap u i::tail := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hi' : i=m
    · subst i
      exact ⟨coarse2Core a u (m+1),by simp [coarse2All,coarse2Prefix,List.append_assoc]⟩
    · obtain ⟨tail,ht⟩ := ih (by omega)
      refine ⟨tail++[coarse2Gap u m]++coarse2Core a u (m+1),?_⟩
      simp only [coarse2All,coarse2Prefix]
      have ht' : coarse2Prefix a u m++coarse2Core a u m=coarse2Prefix a u i++coarse2Core a u i++coarse2Gap u i::tail := ht
      rw [ht']; simp [List.append_assoc]

def globalCoarse2 (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) : HingeSum :=
  polyline 0 (u 0 0) (coarse2All a u m)

theorem globalCoarse2_knots (a : ℝ) (u : ℕ→ℕ→ℝ) (m : ℕ) :
    (globalCoarse2 a u m).knots.length=3*(m+1) := by
  simp [globalCoarse2,coarse2All_length]; omega

/-- A true local chord formula on all two coarse segments of a row. -/
theorem globalCoarse2_core {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (m i k : ℕ)
    (hi : i≤m) (hk : k<2) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    (globalCoarse2 a u m).run ((i:ℝ)*(2*a+1)+((k:ℝ)+t)*a) =
      (1-t)*u i k+t*u i (k+1) := by
  obtain ⟨tail,he⟩ := coarse2_split a u m i hi
  let pre := coarse2Prefix a u i++(coarse2Core a u i).take k
  let seg : Segment := (a,u i (k+1)-u i k)
  let post := (coarse2Core a u i).drop (k+1) ++ tail
  have he' : coarse2All a u m = pre++seg::post := by
    rw [he]
    dsimp only [pre,post,seg]
    interval_cases k <;> simp [coarse2Core,List.append_assoc]
  have hop : ∀ w∈pre++seg::post, 0<w.1 := by
    rw [←he']; exact coarse2All_pos ha u m
  have hw : widths pre=(i:ℝ)*(2*a+1)+(k:ℝ)*a := by
    rw [show pre=coarse2Prefix a u i++(coarse2Core a u i).take k by rfl,widths_append,coarse2Prefix_widths]
    interval_cases k <;> simp [coarse2Core,widths] <;> ring
  have hv : rises pre=u i k-u 0 0 := by
    rw [show pre=coarse2Prefix a u i++(coarse2Core a u i).take k by rfl,rises_append,coarse2Prefix_rises]
    interval_cases k <;> simp [coarse2Core,rises] <;> ring
  have h := polyline_on 0 (u 0 0) ((i:ℝ)*(2*a+1)+((k:ℝ)+t)*a) pre seg post hop
    (by rw [hw]; nlinarith [mul_nonneg ht ha.le]) (by rw [hw]; dsimp [seg]; nlinarith [mul_nonneg (sub_nonneg.mpr ht') ha.le])
  unfold globalCoarse2
  rw [he',h,hw,hv]
  dsimp [seg]
  field_simp [ha.ne']
  ring

theorem globalCoarse2_gap {a : ℝ} (ha : 0<a) (u : ℕ→ℕ→ℝ) (m i : ℕ)
    (hi : i<m) (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    (globalCoarse2 a u m).run ((i:ℝ)*(2*a+1)+2*a+t) =
      (1-t)*u i 2+t*u (i+1) 0 := by
  obtain ⟨tail,he⟩ := gap2_split a u m i hi
  let pre := coarse2Prefix a u i++coarse2Core a u i
  have hpos : ∀ w∈pre++coarse2Gap u i::tail, 0<w.1 := by
    rw [←he]; exact coarse2All_pos ha u m
  have hw : widths pre=(i:ℝ)*(2*a+1)+2*a := by simp [pre,widths_append,coarse2Prefix_widths,coarse2Core_widths]
  have hv : rises pre=u i 2-u 0 0 := by simp [pre,rises_append,coarse2Prefix_rises,coarse2Core_rises]
  have h := polyline_on 0 (u 0 0) ((i:ℝ)*(2*a+1)+2*a+t) pre (coarse2Gap u i) tail hpos
    (by rw [hw]; linarith) (by rw [hw]; simp [coarse2Gap]; linarith)
  unfold globalCoarse2
  rw [he,h,hw,hv]
  simp [coarse2Gap]; ring

end CW2
