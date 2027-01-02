import CW2.OneLayerNet

noncomputable section
namespace CW2.CodeSwitch

/-- Horizontal scalar transport, retaining the second register exactly. -/
def liftQ (F : ℝ→ℝ) (z : Point) : Point := (F z.1,z.2)

@[simp] theorem liftQ_comp (F G : ℝ→ℝ) : liftQ (G ∘ F)=liftQ G ∘ liftQ F := by
  funext z; rfl

theorem compiles_translation (α b : ℝ) : Compiles α 0 (liftQ (fun x => x+b)) := by
  have h : liftQ (fun x => x+b) = (⟨1,0,0,1,b,0⟩ : Affine).run := by
    funext z; simp [liftQ,Affine.run]
  rw [h]; exact compiles_affine α _

/-- The scalar kink with slopes 1 and α, and its actual inverse. -/
def fall (α a x : ℝ) := a-rho α (a-x)
def rise (α a x : ℝ) := a-invRho α (a-x)

theorem fall_left {α a x : ℝ} (hb : α<1) (hx : x≤ a) : fall α a x=x := by
  rw [fall,rho_of_nonneg hb.le (sub_nonneg.mpr hx)]; ring

theorem fall_right {α a x : ℝ} (hb : α<1) (hx : a≤ x) : fall α a x=a+α*(x-a) := by
  rw [fall,rho_of_nonpos hb.le (sub_nonpos.mpr hx)]; ring

theorem rise_left {α a x : ℝ} (ha : 0<α) (hb : α<1) (hx : x≤ a) : rise α a x=x := by
  rw [rise,invRho,min_eq_left]
  · ring
  · rw [le_div_iff₀ ha]; nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hb.le)]

theorem rise_right {α a x : ℝ} (ha : 0<α) (hb : α<1) (hx : a≤ x) : rise α a x=a+(x-a)/α := by
  rw [rise,invRho,min_eq_right]
  · ring
  · rw [div_le_iff₀ ha]; nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hb.le)]

@[simp] theorem rise_fall {α : ℝ} (ha : 0<α) (hb : α<1) (a x : ℝ) : rise α a (fall α a x)=x := by
  simp only [rise,fall,sub_sub_cancel,invRho_rho ha hb]

@[simp] theorem fall_rise {α : ℝ} (ha : 0<α) (hb : α<1) (a x : ℝ) : fall α a (rise α a x)=x := by
  simp only [rise,fall,sub_sub_cancel,rho_invRho ha hb]

theorem fall_mono {α : ℝ} (ha : 0<α) (a : ℝ) : Monotone (fall α a) := by
  intro x y hxy
  unfold fall rho
  have h1 : a-y≤ a-x := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  linarith [max_le_max h1 h2]

theorem rise_mono {α : ℝ} (ha : 0<α) (a : ℝ) : Monotone (rise α a) := by
  intro x y hxy
  unfold rise invRho
  have h1 : a-y≤ a-x := by linarith
  have h2 := div_le_div_of_nonneg_right h1 ha.le
  linarith [min_le_min h1 h2]

theorem fall_continuous (α a : ℝ) : Continuous (fall α a) := by unfold fall rho; fun_prop
theorem rise_continuous (α a : ℝ) : Continuous (rise α a) := by unfold rise invRho; fun_prop

theorem compiles_fall {α : ℝ} (hb : α<1) (a : ℝ) : Compiles α 1 (liftQ (fall α a)) := by
  intro K hK
  obtain ⟨b,hb'⟩ := exists_bias K hK Prod.snd continuous_snd
  let N : Net := .layer ⟨-1,0,0,1,a,b⟩ (.out ⟨-1,0,0,1,a,-b⟩)
  refine ⟨N,by rfl,?_⟩
  intro z hz
  simp only [N,Net.eval,Affine.run,neg_one_mul,zero_mul,one_mul,zero_add,add_zero,
    liftQ,fall, rho_of_nonneg hb.le (hb' z hz)]
  apply Prod.ext <;> dsimp
  · rw [show -z.1+a=a-z.1 by ring]; ring
  · ring

theorem compiles_rise {α : ℝ} (ha : 0<α) (hb : α<1) (a : ℝ) : Compiles α 1 (liftQ (rise α a)) := by
  intro K hK
  obtain ⟨b,hb'⟩ := exists_bias K hK Prod.snd continuous_snd
  let N : Net := .layer ⟨1,0,0,1,-a,b⟩ (.out ⟨1/α,0,0,1,a,-b⟩)
  refine ⟨N,by rfl,?_⟩
  intro z hz
  simp only [N,Net.eval,Affine.run,zero_mul,one_mul,zero_add,add_zero,
    liftQ,rise, invRho_via_rho ha hb, rho_of_nonneg hb.le (hb' z hz)]
  apply Prod.ext <;> dsimp
  · rw [show -(a-z.1)=z.1+-a by ring]; ring
  · ring

/-- Clipped ramp length, zero to the left and saturated to the right. -/
def clip (t l x : ℝ) := min (max (x-t) 0) l

theorem clip_left {t l x : ℝ} (hl : 0≤ l) (hx : x≤ t) : clip t l x=0 := by
  simp [clip,max_eq_right (sub_nonpos.mpr hx),min_eq_left hl]

theorem clip_right {t l x : ℝ} (hl : 0≤ l) (hx : t+l≤ x) : clip t l x=l := by
  rw [clip,max_eq_left (by linarith : 0≤ x-t),min_eq_right (by linarith)]

theorem clip_mid {t l x : ℝ} (hx : t≤ x) (hx' : x≤ t+l) : clip t l x=x-t := by
  rw [clip,max_eq_left (sub_nonneg.mpr hx),min_eq_left (by linarith)]

def ramp (α t l x : ℝ) := x-(1-α)*clip t l x

def rampInv (α t l : ℝ) := rise α t ∘ fall α (t+α*l)

theorem ramp_factor {α t l : ℝ} (ha : 0<α) (hb : α<1) (hl : 0≤ l) :
    ramp α t l = rise α (t+α*l) ∘ fall α t := by
  funext x
  have hαl := mul_nonneg ha.le hl
  by_cases hx : x≤ t
  · rw [ramp,clip_left hl hx,Function.comp_apply,fall_left hb hx,rise_left ha hb (by linarith)]
    ring
  push_neg at hx
  by_cases hh : x≤ t+l
  · have he : t+α*(x-t)≤ t+α*l := by nlinarith [mul_le_mul_of_nonneg_left (show x-t≤ l by linarith) ha.le]
    rw [ramp,clip_mid hx.le hh,Function.comp_apply,fall_right hb hx.le,rise_left ha hb he]
    ring
  push_neg at hh
  have he : t+α*l≤ t+α*(x-t) := by nlinarith [mul_le_mul_of_nonneg_left (show l≤ x-t by linarith) ha.le]
  rw [ramp,clip_right hl hh.le,Function.comp_apply,fall_right hb hx.le,rise_right ha hb he]
  field_simp [ha.ne']; ring

theorem ramp_mono {α t l : ℝ} (ha : 0<α) (hb : α<1) (hl : 0≤ l) : Monotone (ramp α t l) := by
  rw [ramp_factor ha hb hl]; exact (rise_mono ha _).comp (fall_mono ha _)

theorem ramp_continuous {α t l : ℝ} (ha : 0<α) (hb : α<1) (hl : 0≤ l) : Continuous (ramp α t l) := by
  rw [ramp_factor ha hb hl]; exact (rise_continuous _ _).comp (fall_continuous _ _)

theorem rampInv_continuous (α t l : ℝ) : Continuous (rampInv α t l) :=
  (rise_continuous _ _).comp (fall_continuous _ _)

@[simp] theorem rampInv_ramp {α t l : ℝ} (ha : 0<α) (hb : α<1) (hl : 0≤ l) (x : ℝ) :
    rampInv α t l (ramp α t l x)=x := by
  rw [ramp_factor ha hb hl]; simp [rampInv,ha,hb]

@[simp] theorem ramp_rampInv {α t l : ℝ} (ha : 0<α) (hb : α<1) (hl : 0≤ l) (x : ℝ) :
    ramp α t l (rampInv α t l x)=x := by
  rw [ramp_factor ha hb hl]; simp [rampInv,ha,hb]

theorem compiles_ramp {α t l : ℝ} (ha : 0<α) (hb : α<1) (hl : 0≤ l) : Compiles α 2 (liftQ (ramp α t l)) := by
  rw [ramp_factor ha hb hl,liftQ_comp]
  exact compiles_seq (compiles_fall hb _) (compiles_rise ha hb _)

theorem compiles_rampInv {α : ℝ} (ha : 0<α) (hb : α<1) (t l : ℝ) : Compiles α 2 (liftQ (rampInv α t l)) := by
  rw [rampInv,liftQ_comp]
  exact compiles_seq (compiles_fall hb _) (compiles_rise ha hb _)

/-- A quotient of two same-left compression ramps is one compression or
one expansion ramp, not a composition of two full ramps. -/
theorem ramp_extend {α t l u : ℝ} (ha : 0<α) (hb : α<1) (hl : 0≤ l) (hlu : l≤ u) (x : ℝ) :
    ramp α (t+α*l) (u-l) (ramp α t l x) = ramp α t u x := by
  have hu : 0≤ u := hl.trans hlu
  by_cases hx : x≤ t+l
  · have hsmall := ramp_mono (t:=t) ha hb hl hx
    rw [show ramp α t l (t+l)=t+l-(1-α)*l by rw [ramp,clip_right hl (le_refl (t+l))]] at hsmall
    have hsmall' : ramp α t l x≤ t+α*l := by linarith
    rw [ramp,clip_left (sub_nonneg.mpr hlu) hsmall']
    have he : clip t l x=clip t u x := by
      by_cases hh : x≤ t
      · rw [clip_left hl hh,clip_left hu hh]
      · push_neg at hh; rw [clip_mid hh.le hx,clip_mid hh.le (by linarith)]
    simp [ramp,he]
  push_neg at hx
  rw [show ramp α t l x=x-(1-α)*l by rw [ramp,clip_right hl hx.le]]
  have hsub : x-(1-α)*l-(t+α*l)=x-(t+l) := by ring
  rw [ramp,clip,hsub,max_eq_left (by linarith : 0≤ x-(t+l))]
  by_cases hxu : x≤ t+u
  · rw [min_eq_left (by linarith : x-(t+l) ≤ u-l),ramp,clip_mid (by linarith : t≤ x) hxu]; ring
  · push_neg at hxu
    rw [min_eq_right (by linarith : u-l≤ x-(t+l)),ramp,clip_right hu hxu.le]; ring

theorem quotient_exists {α t l u : ℝ} (ha : 0<α) (hb : α<1) (hl : 0≤ l) (hu : 0≤ u) :
    ∃ F : ℝ→ℝ, Continuous F ∧ Compiles α 2 (liftQ F) ∧
      ∀ x, F (ramp α t l x)=ramp α t u x := by
  rcases le_total l u with h|h
  · exact ⟨ramp α (t+α*l) (u-l),ramp_continuous ha hb (sub_nonneg.mpr h),
      compiles_ramp ha hb (sub_nonneg.mpr h),ramp_extend ha hb hl h⟩
  · refine ⟨rampInv α (t+α*u) (l-u),rampInv_continuous _ _ _,compiles_rampInv ha hb _ _,?_⟩
    intro x
    rw [←ramp_extend ha hb hu h x,rampInv_ramp ha hb (sub_nonneg.mpr h)]

/-- A finite reference gap with group-dependent compression lengths. -/
structure Gap where
  start : ℝ
  len : ℕ→ℝ

def Gap.before (u v : Gap) : Prop := ∀ g, u.start+u.len g≤ v.start

def clips (ls : List Gap) (g : ℕ) (x : ℝ) : ℝ :=
  (ls.map fun d => clip d.start (d.len g) x).sum

def reference (α b : ℝ) (ls : List Gap) (g : ℕ) (x : ℝ) : ℝ :=
  x+b-(1-α)*clips ls g x

@[simp] theorem clips_nil (g : ℕ) (x : ℝ) : clips [] g x=0 := rfl
@[simp] theorem clips_cons (d : Gap) (ls : List Gap) (g : ℕ) (x : ℝ) :
    clips (d::ls) g x=clip d.start (d.len g) x+clips ls g x := rfl

theorem clips_zero (ls : List Gap) (g : ℕ) (x : ℝ)
    (hpos : ∀ d∈ls, ∀ k, 0≤ d.len k) (hx : ∀ d∈ls, x≤ d.start) : clips ls g x=0 := by
  induction ls with
  | nil => rfl
  | cons d ls ih =>
    rw [clips_cons,clip_left (hpos d List.mem_cons_self g) (hx d List.mem_cons_self),
      ih (fun u hu => hpos u (List.mem_cons_of_mem _ hu)) (fun u hu => hx u (List.mem_cons_of_mem _ hu)),add_zero]

/-- Peel the leftmost gap using a ramp which is the identity on its right.
The reference map is therefore an increasing surjection. -/
theorem reference_factor {α b : ℝ} (ha : 0<α) (hb : α<1) (d : Gap) (ls : List Gap) (g : ℕ)
    (hd : ∀ k, 0≤ d.len k) (hpos : ∀ u∈ls,∀ k,0≤ u.len k)
    (hsep : ∀ u∈ls,d.before u) :
    reference α b (d::ls) g =
      reference α (b-(1-α)*d.len g) ls g ∘ (fun x => ramp α d.start (d.len g) x+(1-α)*d.len g) := by
  funext x
  let t := d.start+d.len g
  let y := ramp α d.start (d.len g) x+(1-α)*d.len g
  have hsame : clips ls g y=clips ls g x := by
    by_cases hx : x≤ t
    · have hy := ramp_mono (t:=d.start) ha hb (hd g) hx
      rw [show ramp α d.start (d.len g) t=t-(1-α)*d.len g by rw [ramp,clip_right (hd g) (le_refl t)]] at hy
      have hy' : y≤ t := by dsimp [y]; linarith
      rw [clips_zero ls g y hpos (fun u hu => hy'.trans (hsep u hu g)),
        clips_zero ls g x hpos (fun u hu => hx.trans (hsep u hu g))]
    · push_neg at hx
      have hy : y=x := by dsimp [y]; rw [ramp,clip_right (hd g) hx.le]; ring
      rw [hy]
  change reference α b (d::ls) g x=reference α (b-(1-α)*d.len g) ls g y
  rw [reference,reference,clips_cons,hsame]
  dsimp [y,ramp]; ring

theorem reference_mono_surj {α : ℝ} (ha : 0<α) (hb : α<1) (ls : List Gap)
    (hpos : ∀ d∈ls,∀ k,0≤ d.len k) (hsep : ls.Pairwise Gap.before) (b : ℝ) (g : ℕ) :
    Monotone (reference α b ls g) ∧ Function.Surjective (reference α b ls g) ∧ Continuous (reference α b ls g) := by
  induction ls generalizing b with
  | nil =>
    constructor
    · intro x y hxy; simp [reference]; linarith
    constructor
    · intro y; refine ⟨y-b,?_⟩; simp [reference]
    · unfold reference; simp; fun_prop
  | cons d ls ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsep
    have hd := hpos d List.mem_cons_self
    have hpos' : ∀ u∈ls,∀ k,0≤ u.len k := fun u hu => hpos u (List.mem_cons_of_mem _ hu)
    rw [reference_factor ha hb d ls g hd hpos' hhead]
    obtain ⟨hm,hs,hc⟩ := ih hpos' htail (b-(1-α)*d.len g)
    refine ⟨hm.comp ?_,hs.comp ?_,hc.comp ?_⟩
    · intro x y hxy; exact add_le_add_right (ramp_mono ha hb (hd g) hxy) _
    · intro y; refine ⟨rampInv α d.start (d.len g) (y-(1-α)*d.len g),?_⟩
      dsimp only; rw [ramp_rampInv ha hb (hd g)]; ring
    · exact (ramp_continuous ha hb (hd g)).add continuous_const

/-- Every pair of reference address maps is linked by at most two hidden
layers per gap; the proof constructs the transport, not an assumed inverse. -/
theorem transport_exists {α : ℝ} (ha : 0<α) (hb : α<1) (ls : List Gap)
    (hpos : ∀ d∈ls,∀ k,0≤ d.len k) (hsep : ls.Pairwise Gap.before)
    (b b' : ℝ) (g h : ℕ) :
    ∃ F : ℝ→ℝ, Continuous F ∧ Compiles α (2*ls.length) (liftQ F) ∧
      ∀ x, F (reference α b ls g x)=reference α b' ls h x := by
  induction ls generalizing b b' with
  | nil =>
    refine ⟨fun x => x+(b'-b),by fun_prop,by simpa using compiles_translation α (b'-b),?_⟩
    intro x; simp [reference]
  | cons d ls ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsep
    have hd := hpos d List.mem_cons_self
    have hpos' : ∀ u∈ls,∀ k,0≤ u.len k := fun u hu => hpos u (List.mem_cons_of_mem _ hu)
    let l := d.len g
    let u := d.len h
    let c := 1-α
    let b0 := b-c*l
    let b1 := b'-c*u
    let s := b1-b0
    let t := d.start+max l u
    have hl : 0≤ l := hd g
    have hu : 0≤ u := hd h
    have htl : d.start+l≤ t := by dsimp [t]; linarith [le_max_left l u]
    have htu : d.start+u≤ t := by dsimp [t]; linarith [le_max_right l u]
    have htsep : ∀ v∈ls,t≤ v.start := by
      intro v hv; dsimp [t]; rcases le_total l u with he|he
      · rw [max_eq_right he]; exact hhead v hv h
      · rw [max_eq_left he]; exact hhead v hv g
    obtain ⟨T,hTc,hTcmp,hT⟩ := ih hpos' htail b0 b1
    obtain ⟨J,hJc,hJcmp,hJ⟩ := quotient_exists (t:=d.start) ha hb hl hu
    let U : ℝ→ℝ := fun z => J (z-b-s)+b'
    have hUcmp : Compiles α 2 (liftQ U) := by
      have hc := compiles_seq (compiles_seq (compiles_translation α (-b-s)) hJcmp) (compiles_translation α b')
      have he : liftQ U = (liftQ (fun z => z+b')) ∘ (liftQ J ∘ liftQ (fun z => z+(-b-s))) := by
        funext z; simp only [liftQ,Function.comp_apply,U]; apply Prod.ext <;> dsimp
        congr 1; ring
      rw [he]; simpa using hc
    have hUc : Continuous U := by dsimp [U]; fun_prop
    refine ⟨U∘T,hUc.comp hTc,?_,?_⟩
    · rw [liftQ_comp]
      have hc := compiles_seq hTcmp hUcmp
      convert hc using 1 <;> simp [Nat.mul_succ]
    · intro x
      by_cases hx : x≤ t
      · have hxzero := clips_zero ls g x hpos' (fun v hv => hx.trans (htsep v hv))
        have hxzero' := clips_zero ls h x hpos' (fun v hv => hx.trans (htsep v hv))
        have heG : reference α b (d::ls) g x=ramp α d.start l x+b := by
          simp only [reference,clips_cons,hxzero,add_zero,ramp,l]; ring
        have heH : reference α b' (d::ls) h x=ramp α d.start u x+b' := by
          simp only [reference,clips_cons,hxzero',add_zero,ramp,u]; ring
        let z := ramp α d.start l x+b
        have hz : z-b0≤ t := by
          have hm := ramp_mono (t:=d.start) ha hb hl hx
          rw [show ramp α d.start l t=t-(1-α)*l by rw [ramp,clip_right hl htl]] at hm
          dsimp [z,b0,c]; linarith
        have hzero := clips_zero ls g (z-b0) hpos' (fun v hv => hz.trans (htsep v hv))
        have hzero' := clips_zero ls h (z-b0) hpos' (fun v hv => hz.trans (htsep v hv))
        have hzG : reference α b0 ls g (z-b0)=z := by simp [reference,hzero]
        have hzH : reference α b1 ls h (z-b0)=z+s := by simp [reference,hzero',s]; ring
        have hTz : T z=z+s := by simpa only [hzG,hzH] using hT (z-b0)
        rw [heG,heH,Function.comp_apply,show ramp α d.start l x+b=z by rfl,hTz]
        dsimp [U,z]
        rw [show ramp α d.start l x+b+s-b-s=ramp α d.start l x by ring,hJ]
      · push_neg at hx
        have heG : reference α b (d::ls) g x=reference α b0 ls g x := by
          rw [reference,clips_cons,show clip d.start (d.len g) x=l from clip_right hl (htl.trans hx.le),reference]
          dsimp [b0,c]; ring
        have heH : reference α b' (d::ls) h x=reference α b1 ls h x := by
          rw [reference,clips_cons,show clip d.start (d.len h) x=u from clip_right hu (htu.trans hx.le),reference]
          dsimp [b1,c]; ring
        rw [heG,heH,Function.comp_apply,hT]
        let z := reference α b1 ls h x
        change U z=z
        have hzero := clips_zero ls h t hpos' htsep
        have hm := (reference_mono_surj ha hb ls hpos' htail b1 h).1 hx.le
        rw [reference,hzero,mul_zero,sub_zero] at hm
        change t+b1≤ z at hm
        let w := z-b-s+c*l
        have hw : t≤ w := by dsimp [w,s,b0]; linarith
        have hrG : ramp α d.start l w=z-b-s := by
          rw [ramp,clip_right hl (htl.trans hw)]; dsimp [w,c]; ring
        have hrH : ramp α d.start u w=z-b' := by
          rw [ramp,clip_right hu (htu.trans hw)]; dsimp [w,s,b0,b1,c]; ring
        dsimp [U]; rw [←hrG,hJ,hrH]; ring

end CW2.CodeSwitch
