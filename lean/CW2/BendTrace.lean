import CW2.LayoutDetour

noncomputable section
namespace CW2.Matched

/-- The actual bend parameters, including the physical cut. -/
structure Bend where
  time : ℝ
  center : Point
  vin : Point
  vout : Point

def Bend.run (α : ℝ) (b : Bend) : Point→Point := corner α b.center b.vin b.vout
def Bend.inv (α : ℝ) (b : Bend) : Point→Point := cornerInv α b.center b.vin b.vout

def runBends (α : ℝ) : List Bend→Point→Point
  | [] => id
  | b::bs => runBends α bs ∘ b.run α

def planEval (α : ℝ) (A : Affine) (bs : List Bend) : Point→Point := runBends α bs ∘ A.run

theorem runBends_append (α : ℝ) (u v : List Bend) :
    runBends α (u++v)=runBends α v ∘ runBends α u := by
  induction u with
  | nil => simp [runBends]
  | cons b u ih => simp [runBends,ih,Function.comp_assoc]

theorem planEval_snoc (α : ℝ) (A : Affine) (bs : List Bend) (b : Bend) :
    planEval α A (bs++[b])=b.run α ∘ planEval α A bs := by
  rw [planEval,runBends_append]
  simp [runBends,planEval,Function.comp_assoc]

/-- Strict orientation is preserved by the reflection used for downwards
joins: both determinant factors change sign. -/
theorem normal_mirror (β : ℝ) (v w z : Point) :
    normal β (mirror v) (mirror w) (mirror z)=normal β v w z := by
  have hn : det2 (mirror z) (pSub (mirror w) (pScale β (mirror v))) =
      -det2 z (pSub w (pScale β v)) := by dsimp [mirror,det2,pSub,pScale]; ring
  have hd : det2 (mirror v) (mirror w)= -det2 v w := by dsimp [mirror,det2]; ring
  unfold normal; rw [hn,hd,neg_div_neg_eq]

theorem det2_mirror (v w : Point) : det2 (mirror v) (mirror w)= -det2 v w := by
  dsimp [mirror,det2]; ring

theorem mirror_sub (x y : Point) : pSub (mirror x) (mirror y)=mirror (pSub x y) := by
  apply Prod.ext <;> dsimp [mirror,pSub] <;> ring

theorem mirror_add (x y : Point) : pAdd (mirror x) (mirror y)=mirror (pAdd x y) := by
  apply Prod.ext <;> dsimp [mirror,pAdd] <;> ring

theorem mirror_scale (r : ℝ) (x : Point) : pScale r (mirror x)=mirror (pScale r x) := by
  apply Prod.ext <;> dsimp [mirror,pScale] <;> ring

theorem coords_mirror (α : ℝ) (v w z : Point) :
    coords α (mirror v) (mirror w) (mirror z)=coords α v w z := by
  simp [coords,normal_mirror]

theorem uncoords_mirror (α : ℝ) (v w z : Point) :
    uncoords α (mirror v) (mirror w) z=mirror (uncoords α v w z) := by
  apply Prod.ext <;> dsimp [uncoords,mirror,pAdd,pScale] <;> ring

theorem corner_mirror (α : ℝ) (c v w z : Point) :
    corner α (mirror c) (mirror v) (mirror w) (mirror z)=mirror (corner α c v w z) := by
  unfold corner; rw [mirror_sub,coords_mirror,uncoords_mirror,mirror_add]

def Bend.mirror (b : Bend) : Bend := ⟨b.time,CW2.mirror b.center,CW2.mirror b.vin,CW2.mirror b.vout⟩

theorem runBends_mirror (α : ℝ) (ls : List Bend) (z : Point) :
    runBends α (ls.map Bend.mirror) (mirror z)=mirror (runBends α ls z) := by
  induction ls generalizing z with
  | nil => rfl
  | cons b ls ih =>
    simp only [List.map_cons,runBends,Function.comp_apply,Bend.run,Bend.mirror,corner_mirror]
    exact ih _

def mirrorInit (A : Affine) : Affine := mirrorAffine.after (A.after mirrorAffine)

theorem mirrorInit_eval (A : Affine) (z : Point) :
    (mirrorInit A).run (mirror z)=mirror (A.run z) := by
  simp [mirrorInit]

theorem planEval_mirror (α : ℝ) (A : Affine) (ls : List Bend) (z : Point) :
    planEval α (mirrorInit A) (ls.map Bend.mirror) (mirror z)=mirror (planEval α A ls z) := by
  unfold planEval; simp only [Function.comp_apply,mirrorInit_eval,runBends_mirror]

theorem planEval_mirrorZero (α : ℝ) (A : Affine) (ls : List Bend) (X : ℝ) :
    planEval α (mirrorInit A) (ls.map Bend.mirror) (X,0)=mirror (planEval α A ls (X,0)) := by
  simpa only [mirror_zero] using planEval_mirror α A ls (X,0)

/-- All stored data have explicit semantic certificates from the actual
network construction. In particular there is no asserted graph loader. -/
structure Recorded {α t : ℝ} {c v : Point} (S : TailState α t c v) where
  init : Affine
  steps : List Bend
  init_area : init.det = -1
  count : steps.length=S.net.cost
  eval : ∀ z, planEval α init steps z=S.net.F z
  times : ∀ b∈steps, b.time≤ t
  ordered : steps.Pairwise (fun a b : Bend => a.time < b.time)
  cuts : ∀ k (hk : k < steps.length), let b := steps[k]
    0 < b.time ∧ det2 b.vin b.vout≠0 ∧
    (∀ X∈Set.Ico 0 b.time, planEval α init (steps.take k) (X,0)∈pastZone α b.center b.vin b.vout) ∧
    (∀ X≥b.time, planEval α init (steps.take k) (X,0)=rayAt b.center b.vin b.time X)

/-- Appending a bend records precisely the certified past wedge and live ray. -/
def Recorded.bend {α t : ℝ} {c v : Point} {S : TailState α t c v} (R : Recorded S)
    (ha : 0 < α) (hb : α <1) (ht : 0≤ t) (T : ℝ) (hT : t < T) (w : Point) (hv : det2 v w≠0)
    (hs : ∀ X∈Set.Ico 0 T, S.net.F (X,0)∈pastZone α (rayAt c v t T) v w) :
    Recorded (S.bend ha hb T hT.le w hv) where
  init := R.init
  steps := R.steps++[⟨T,rayAt c v t T,v,w⟩]
  init_area := R.init_area
  count := by simp [R.count]
  eval z := by rw [planEval_snoc,Function.comp_apply,R.eval,TailState.bend_eval]; rfl
  times b hb' := by
    rcases List.mem_append.mp hb' with hm|hm
    · exact (R.times b hm).trans hT.le
    · simp only [List.mem_singleton] at hm; subst b; exact le_rfl
  ordered := by
    rw [List.pairwise_append]
    refine ⟨R.ordered,by simp,?_⟩
    intro a ha b hb'
    simp only [List.mem_singleton] at hb'; subst b
    exact (R.times a ha).trans_lt hT
  cuts k hk := by
    simp only [List.length_append,List.length_singleton] at hk
    by_cases h : k < R.steps.length
    · simp only [List.getElem_append_left h,List.take_append_of_le_length h.le]
      exact R.cuts k h
    · have he : k=R.steps.length := by omega
      subst k
      simp only [List.getElem_append_right (le_refl R.steps.length),Nat.sub_self,List.getElem_singleton]
      rw [List.take_append_of_le_length le_rfl,List.take_length]
      refine ⟨ht.trans_lt hT,hv,?_,?_⟩
      · intro X hx; rw [R.eval]; exact hs X hx
      · intro X hx; rw [R.eval,S.tail X (hT.le.trans hx),rayAt_rebase c v t T X]

/-- Reflect all previous affine and bend maps (including their strict
normal certificates), as in the actual downwards loader construction. -/
def Recorded.mirror {α t : ℝ} {c v : Point} {S : TailState α t c v} (R : Recorded S) :
    Recorded S.mirror where
  init := mirrorInit R.init
  steps := R.steps.map Bend.mirror
  init_area := by rw [mirrorInit,Affine.det_after,Affine.det_after,mirror_det,R.init_area]; norm_num
  count := by simp [R.count]
  eval z := by
    have he := planEval_mirror α R.init R.steps (CW2.mirror z)
    rw [mirror_mirror,R.eval] at he
    exact he
  times b hb := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact R.times v hv
  ordered := by rw [List.pairwise_map]; exact R.ordered
  cuts k hk := by
    have hk' : k < R.steps.length := by simpa using hk
    rw [List.getElem_map,←List.map_take]
    obtain ⟨hpos,hv,hpast,hray⟩ := R.cuts k hk'
    refine ⟨hpos,?_,?_,?_⟩
    · change det2 (CW2.mirror R.steps[k].vin) (CW2.mirror R.steps[k].vout)≠0
      rw [det2_mirror]; exact neg_ne_zero.mpr hv
    · intro X hx
      have hp := hpast X hx
      change normal α R.steps[k].vin R.steps[k].vout (pSub (planEval α R.init (R.steps.take k) (X,0)) R.steps[k].center) <0 ∧
        normal (1/α) R.steps[k].vin R.steps[k].vout (pSub (planEval α R.init (R.steps.take k) (X,0)) R.steps[k].center) <0 at hp
      change normal α (CW2.mirror R.steps[k].vin) (CW2.mirror R.steps[k].vout) (pSub (planEval α (mirrorInit R.init) ((R.steps.take k).map Bend.mirror) (X,0)) (CW2.mirror R.steps[k].center)) <0 ∧
        normal (1/α) (CW2.mirror R.steps[k].vin) (CW2.mirror R.steps[k].vout) (pSub (planEval α (mirrorInit R.init) ((R.steps.take k).map Bend.mirror) (X,0)) (CW2.mirror R.steps[k].center)) <0
      rw [planEval_mirrorZero,mirror_sub,normal_mirror,normal_mirror]
      exact hp
    · intro X hx
      rw [planEval_mirrorZero,hray X hx,mirror_ray] <;> rfl

theorem Recorded.mirror_times {α t : ℝ} {c v : Point} {S : TailState α t c v} (R : Recorded S) :
    R.mirror.steps.map Bend.time=R.steps.map Bend.time := by
  simp [Recorded.mirror,List.map_map,Function.comp_def,Bend.mirror]

def Recorded.relabel {α t t' : ℝ} {c c' v v' : Point} {S : TailState α t c v} (R : Recorded S)
    (ht : t=t') (hc : c=c') (hv : v=v') : Recorded (S.relabel ht hc hv) := by
  subst t'; subst c'; subst v'; exact R

theorem Recorded.relabel_times {α t t' : ℝ} {c c' v v' : Point} {S : TailState α t c v} (R : Recorded S)
    (ht : t=t') (hc : c=c') (hv : v=v') : (R.relabel ht hc hv).steps.map Bend.time=R.steps.map Bend.time := by
  subst t'; subst c'; subst v'; rfl

def initialRecorded (α η C : ℝ) : Recorded (startTail α η C) where
  init := startAffine η C
  steps := []
  init_area := by simp [startAffine,Affine.det]
  count := rfl
  eval := by intro z; rfl
  times := by simp
  ordered := by simp
  cuts := by simp

end CW2.Matched
