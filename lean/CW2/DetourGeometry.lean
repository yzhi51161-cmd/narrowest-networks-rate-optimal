import CW2.Corner
import CW2.SmallScale

noncomputable section
namespace CW2

def dotk (k : ℝ) (z : Point) := z.1+k*z.2

theorem normal_as_dot {β k : ℝ} {v w : Point} (hdet : det2 v w≠0)
    (hd : dotk k v ≠0) (h : dotk k w=β*dotk k v) (z : Point) :
    normal β v w z=dotk k z/dotk k v := by
  unfold normal
  apply (div_eq_div_iff hdet hd).2
  dsimp [dotk,pSub,pScale,det2] at *
  linear_combination (z.1*v.2-z.2*v.1)*h

def detourK1 (β η G M : ℝ) := (β*η-G)/(M-β)
def detourK2 (β G M : ℝ) := G*(1-β)/(M*(1+β))
def detourK3 (β η G M : ℝ) := (β*G-η)/(β*M-1)
def gapMargin (β G : ℝ) := G*(1-|1-β|/(1+β))/2

theorem gapMargin_pos {β G : ℝ} (hβ : 0<β) (hG : 0<G) :
    0<gapMargin β G := by
  have h : |1-β|<1+β := by
    rw [abs_lt]; constructor <;> linarith
  have he : |1-β|/(1+β)<1 := (div_lt_one (by positivity)).2 h
  unfold gapMargin
  exact div_pos (mul_pos hG (sub_pos.mpr he)) (by norm_num)

/-- Quantitative half-plane separation for one outward triangular return.
H bounds previous phase displacements from the current endpoint; d is a
positive horizontal distance of all earlier vertices from that endpoint. -/
structure DetourControl (β η G H d M : ℝ) : Prop where
  pos : 0<M
  big : G<η*M
  leftden : β<M
  rightden : 1<β*M
  leftsmall : |detourK1 β η G M| * H<d
  topsmall : |detourK2 β G M| * H<gapMargin β G
  rightsmall : |detourK3 β η G M| * H<G

/-- The three normals are explicitly controlled at large height. -/
theorem detour_normals {β η G H d M : ℝ} (hβ : 0<β) (hη : 0<η) (hG : 0<G)
    (hc : DetourControl β η G H d M) :
    (∀ z : Point, normal β (η,1) (G,M) z =
      dotk (detourK1 β η G M) z / dotk (detourK1 β η G M) (η,1)) ∧
    (∀ z : Point, normal β (G,M) (G,-M) z =
      dotk (detourK2 β G M) z / dotk (detourK2 β G M) (G,M)) ∧
    (∀ z : Point, normal β (G,-M) (η,-1) z =
      dotk (detourK3 β η G M) z / dotk (detourK3 β η G M) (G,-M)) ∧
    0<dotk (detourK1 β η G M) (η,1) ∧
    0<dotk (detourK2 β G M) (G,M) ∧
    0<dotk (detourK3 β η G M) (G,-M) := by
  have h1 : 0<M-β := sub_pos.mpr hc.leftden
  have h3 : 0<β*M-1 := sub_pos.mpr hc.rightden
  have e1 : dotk (detourK1 β η G M) (η,1)=(η*M-G)/(M-β) := by
    unfold dotk detourK1; dsimp; field_simp [h1.ne']; ring
  have e2 : dotk (detourK2 β G M) (G,M)=2*G/(1+β) := by
    unfold dotk detourK2; dsimp; field_simp [hc.pos.ne',show 1+β≠0 by positivity]; ring
  have e3 : dotk (detourK3 β η G M) (G,-M)=(η*M-G)/(β*M-1) := by
    unfold dotk detourK3; dsimp; field_simp [h3.ne']; ring
  have hp1 : 0<dotk (detourK1 β η G M) (η,1) := e1 ▸ div_pos (sub_pos.mpr hc.big) h1
  have hp2 : 0<dotk (detourK2 β G M) (G,M) := e2 ▸ div_pos (by positivity) (by positivity)
  have hp3 : 0<dotk (detourK3 β η G M) (G,-M) := e3 ▸ div_pos (sub_pos.mpr hc.big) h3
  refine ⟨?_,?_,?_,hp1,hp2,hp3⟩
  · intro z; apply normal_as_dot _ hp1.ne' _ z
    · dsimp [det2]; nlinarith [hc.big]
    · unfold dotk detourK1; dsimp; field_simp [h1.ne']; ring
  · intro z; apply normal_as_dot _ hp2.ne' _ z
    · dsimp [det2]; nlinarith [mul_pos hG hc.pos]
    · unfold dotk detourK2; dsimp; field_simp [hc.pos.ne',show 1+β≠0 by positivity]; ring
  · intro z; apply normal_as_dot _ hp3.ne' _ z
    · dsimp [det2]; nlinarith [hc.big]
    · unfold dotk detourK3; dsimp; field_simp [h3.ne']; ring

theorem abs_mul_le_H (k p H : ℝ) (hp : |p|≤H) :
    k*p≤|k| * H := by
  calc
    _ ≤ |k*p| := le_abs_self _
    _ = |k| * |p| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (abs_nonneg k)

/-- Every previous vertex is strictly on the past side of all three cuts.
For the top and the final cuts the current endpoint itself is also allowed. -/
theorem detour_past_vertices {β η G H d M : ℝ} (hβ : 0<β) (hη : 0<η) (hG : 0<G)
    (hc : DetourControl β η G H d M) (z : Point)
    (hx : z.1≤ -d) (hp : |z.2|≤H) :
    normal β (η,1) (G,M) z <0 := by
  obtain ⟨he,_,_,hd,_,_⟩ := detour_normals hβ hη hG hc
  rw [he z]
  apply div_neg_of_neg_of_pos _ hd
  unfold dotk
  linarith [abs_mul_le_H (detourK1 β η G M) z.2 H hp,hc.leftsmall]

theorem detour_past_top {β η G H d M : ℝ} (hβ : 0<β) (hη : 0<η) (hG : 0<G)
    (hc : DetourControl β η G H d M) (z : Point)
    (hx : z.1≤0) (hp : |z.2|≤H) :
    normal β (G,M) (G,-M) (pSub z (G/2,M/2)) <0 := by
  obtain ⟨_,he,_,_,hd,_⟩ := detour_normals hβ hη hG hc
  rw [he]; apply div_neg_of_neg_of_pos _ hd
  let k := detourK2 β G M
  have hk : |k| * M=G*|1-β|/(1+β) := by
    dsimp [k,detourK2]; rw [abs_div,abs_mul,abs_of_pos hG,abs_of_pos (mul_pos hc.pos (show 0<1+β by positivity))]
    field_simp [hc.pos.ne',show 1+β≠0 by positivity] <;> ring
  have htop := hc.topsmall
  change |k| * H<gapMargin β G at htop
  unfold gapMargin at htop
  have hneg := abs_mul_le_H k z.2 H hp
  have hm := mul_le_mul_of_nonneg_right (neg_le_abs k) hc.pos.le
  change z.1-G/2+k*(z.2-M/2)<0
  rw [mul_sub]
  have heq : G*(1-|1-β|/(1+β))/2=(G-|k| * M)/2 := by rw [hk]; ring
  rw [heq] at htop
  linarith

theorem detour_past_right {β η G H d M : ℝ} (hβ : 0<β) (hη : 0<η) (hG : 0<G)
    (hc : DetourControl β η G H d M) (z : Point)
    (hx : z.1≤0) (hp : |z.2|≤H) :
    normal β (G,-M) (η,-1) (pSub z (G,0)) <0 := by
  obtain ⟨_,_,he,_,_,hd⟩ := detour_normals hβ hη hG hc
  rw [he]; apply div_neg_of_neg_of_pos _ hd
  have h := abs_mul_le_H (detourK3 β η G M) z.2 H hp
  change z.1-G+detourK3 β η G M*(z.2-0)<0
  linarith [hc.rightsmall]

theorem detour_apex_right {β η G H d M : ℝ} (hβ : 0<β) (hη : 0<η) (hG : 0<G)
    (hc : DetourControl β η G H d M) :
    normal β (G,-M) (η,-1) (pSub (G/2,M/2) (G,0)) <0 := by
  obtain ⟨_,_,he,_,_,hd⟩ := detour_normals hβ hη hG hc
  rw [he]; apply div_neg_of_neg_of_pos _ hd
  change G/2-G+detourK3 β η G M*(M/2-0)<0
  change 0<G+detourK3 β η G M*(-M) at hd
  linarith

def invHeightK1 (β η G t : ℝ) := t*(β*η-G)/(1-β*t)
def invHeightK2 (β G t : ℝ) := t*G*(1-β)/(1+β)
def invHeightK3 (β η G t : ℝ) := t*(β*G-η)/(β-t)

theorem invHeightK1_cont (β η G : ℝ) : ContinuousAt (invHeightK1 β η G) 0 := by
  unfold invHeightK1
  apply ContinuousAt.div <;> try fun_prop
  norm_num

theorem invHeightK2_cont (β G : ℝ) : ContinuousAt (invHeightK2 β G) 0 := by
  unfold invHeightK2
  fun_prop

theorem invHeightK3_cont {β : ℝ} (hβ : 0<β) (η G : ℝ) :
    ContinuousAt (invHeightK3 β η G) 0 := by
  unfold invHeightK3
  apply ContinuousAt.div <;> try fun_prop
  simpa using hβ.ne'

/-- A single positive radius guarantees all the strict separation tests, and
the statement remains valid for smaller inverse heights. -/
theorem detour_radius {β η G H d : ℝ} (hβ : 0<β) (hη : 0<η)
    (hG : 0<G) (hH : 0≤H) (hd : 0<d) :
    ∃ r : ℝ, 0<r ∧ ∀ t : ℝ, 0<t → t≤r → DetourControl β η G H d (1/t) := by
  have hm := gapMargin_pos hβ hG
  let τ := min d (min (gapMargin β G) G)/(H+1)
  have hτ : 0<τ := by dsimp [τ]; positivity
  obtain ⟨r1,hr1,h1⟩ := Metric.continuousAt_iff.mp (invHeightK1_cont β η G) τ hτ
  obtain ⟨r2,hr2,h2⟩ := Metric.continuousAt_iff.mp (invHeightK2_cont β G) τ hτ
  obtain ⟨r3,hr3,h3⟩ := Metric.continuousAt_iff.mp (invHeightK3_cont hβ η G) τ hτ
  let constraints : List (ℝ×ℝ) :=
    [(1,r1),(1,r2),(1,r3),(β,1/2),(1,β/2),(G,η/2)]
  have hc : ∀ z∈constraints, 0<z.2 := by
    intro z hz; simp [constraints] at hz
    rcases hz with e|e|e|e|e|e <;> subst z <;> positivity
  obtain ⟨r,hr,_,hall⟩ := choose_small_scale constraints hc
  have hr1' : r<r1 := by simpa using hall (1,r1) (by simp [constraints])
  have hr2' : r<r2 := by simpa using hall (1,r2) (by simp [constraints])
  have hr3' : r<r3 := by simpa using hall (1,r3) (by simp [constraints])
  have hrβ : r*β<1/2 := by simpa [abs_of_pos hβ] using hall (β,1/2) (by simp [constraints])
  have hβr : r<β/2 := by simpa using hall (1,β/2) (by simp [constraints])
  have hrG : r*G<η/2 := by simpa [abs_of_pos hG] using hall (G,η/2) (by simp [constraints])
  refine ⟨r,hr,?_⟩
  intro t ht htr
  have htβ : β*t<1 := by nlinarith [mul_le_mul_of_nonneg_right htr hβ.le]
  have hβt : t<β := by linarith
  have htG : G*t<η := by nlinarith [mul_le_mul_of_nonneg_right htr hG.le]
  have ht0 : 0<1/t := by positivity
  have ht1 : β<1/t := (lt_div_iff₀ ht).2 htβ
  have ht2 : 1<β*(1/t) := by rw [mul_one_div,lt_div_iff₀ ht]; simpa using hβt
  have ht3 : G<η*(1/t) := by rw [mul_one_div,lt_div_iff₀ ht]; simpa using htG
  have e1 : detourK1 β η G (1/t)=invHeightK1 β η G t := by
    unfold detourK1 invHeightK1
    field_simp [ht.ne',show 1-β*t≠0 by linarith,show 1/t-β≠0 by linarith] <;> ring
  have e2 : detourK2 β G (1/t)=invHeightK2 β G t := by
    unfold detourK2 invHeightK2
    field_simp [ht.ne',show 1+β≠0 by positivity] <;> ring
  have e3 : detourK3 β η G (1/t)=invHeightK3 β η G t := by
    unfold detourK3 invHeightK3
    field_simp [ht.ne',show β-t≠0 by linarith,show β*(1/t)-1≠0 by linarith] <;> ring
  have hi1 : |invHeightK1 β η G t|<τ := by
    have h := h1 (x:=t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact htr.trans_lt hr1')
    simpa [Real.dist_eq,invHeightK1] using h
  have hi2 : |invHeightK2 β G t|<τ := by
    have h := h2 (x:=t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact htr.trans_lt hr2')
    simpa [Real.dist_eq,invHeightK2] using h
  have hi3 : |invHeightK3 β η G t|<τ := by
    have h := h3 (x:=t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact htr.trans_lt hr3')
    simpa [Real.dist_eq,invHeightK3] using h
  have hbound (x : ℝ) (hx : |x|<τ) : |x| * H<min d (min (gapMargin β G) G) := by
    have hh := mul_lt_mul_of_pos_right hx (show 0<H+1 by linarith)
    have he : τ*(H+1)=min d (min (gapMargin β G) G) := by
      unfold τ; field_simp [show H+1≠0 by linarith]
    rw [he] at hh
    nlinarith [abs_nonneg x]
  refine ⟨ht0,ht3,ht1,ht2,?_,?_,?_⟩
  · rw [e1]; exact (hbound _ hi1).trans_le (min_le_left ..)
  · rw [e2]; exact (hbound _ hi2).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · rw [e3]; exact (hbound _ hi3).trans_le ((min_le_right _ _).trans (min_le_right _ _))

theorem choose_detour_height {α η G H d : ℝ} (ha : 0<α) (hb : α<1)
    (hη : 0<η) (hG : 0<G) (hH : 0≤H) (hd : 0<d) :
    ∃ M : ℝ, DetourControl α η G H d M ∧ DetourControl (1/α) η G H d M := by
  obtain ⟨r,hr,h1⟩ := detour_radius ha hη hG hH hd
  obtain ⟨s,hs,h2⟩ := detour_radius (show 0<1/α by positivity) hη hG hH hd
  let t := min r s
  have ht : 0<t := lt_min hr hs
  exact ⟨1/t,h1 t ht (min_le_left ..),h2 t ht (min_le_right ..)⟩

end CW2
