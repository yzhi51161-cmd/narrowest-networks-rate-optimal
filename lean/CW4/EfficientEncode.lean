import CW4.EncodeNet

/-! Layer-exact compilation with a reusable empty register and a single
broadcast shear. Affine changes of basis have zero hidden-layer cost. -/
noncomputable section
namespace CW4.Upper
open Set
set_option maxHeartbeats 1500000

private def rowAx {m} (j : Fin m) (a b : V m) : Aff m m :=
  LinearMap.toAffineMap {
    toFun := fun x i => a i*x i + b i*x j
    map_add' := by intro x z; funext i; simp [mul_add]; ring
    map_smul' := by intro c x; funext i; simp; ring }

private def mix {m} (j k : Fin m) (δ : ℝ) : Aff m m :=
  rowAx j (fun i => if i=k then δ else 1) (fun i => if i=k then 1 else 0)

private def bcast {m} (j : Fin m) (S : Set (Fin m)) [DecidablePred (·∈S)]
    (c : ℝ) : Aff m m := rowAx j 1 (fun a => if a∈S ∧ a≠j then c else 0)

private theorem trackAdd {m n α y u} {X : State m} (hX : ContinuousOn X seg)
    (hy : ∀t, X t y=t) (hw : Addable α n ({y}:Set (Fin m)) (fun t _=>t) u)
    (a : Fin m) (ha : a≠y) (c : ℝ) :
    Tracks α m n seg X (plus X a (fun t=>c*u t)) := by
  exact hw.run a (by simpa using ha) c X hX (by intro t k hk; obtain rfl : k=y := hk; exact hy t)

-- Compute u once in the empty target. Copy it to a free scratch register,
-- apply the periodic shear back into the target, then erase the scratch.
private theorem codeClean {m n d α y u G} {X : State m}
    (ha : 0<α) (ha' : α<1) (hX : ContinuousOn X seg) (hy : ∀t,X t y=t)
    (hw : Addable α n ({y}:Set (Fin m)) (fun t _=>t) u)
    (hG : GlobalApprox α 2 d (planeShear G))
    (j k : Fin m) (hjy : j≠y) (hkj : k≠j)
    (hej : ∀t, X t j=0) (hek : ∀t,X t k=0) :
    Tracks α m (n+d) seg X (plus X j (fun t => u t - G (u t))) := by
  let A := plus X j (fun t=>1*u t)
  let M := mix j k 0
  let B := M ∘ A
  let Q := plus B j (fun t=>(-1)*G (B t k))
  have hA : ContinuousOn A seg := continuousOn_plus hX j (continuousOn_const.mul hw.cont)
  have hB : ContinuousOn B seg := M.continuous_of_finiteDimensional.comp_continuousOn hA
  have hQ : ContinuousOn Q seg := continuousOn_plus hB j (continuousOn_const.mul
    ((cont_of_shear hG).comp_continuousOn ((continuous_apply k).comp_continuousOn hB)))
  have trA := trackAdd hX hy hw j hjy 1
  have trB := tracks_chain trA hA (Tracks.affine A M (α:=α) (w:=m))
  have trQ := tracks_chain trB hB (track_unary ha ha' k j hkj hB
    (fun _ _ => mem_univ _) (unary_global hG) (-1))
  have tr := tracks_chain trQ hQ (track_scale α Q k 0)
  simp only [Nat.add_zero] at tr
  apply tr.congr (eqOn_refl _ _)
  intro t ht; funext l
  by_cases hl : l=j
  · subst l; simp [Q,B,M,A,Function.comp_apply,mix,rowAx,scale,plus,hkj,hkj.symm,hej,sub_eq_add_neg]
  · by_cases hk : l=k
    · subst l; simp [scale,plus,hkj,hek]
    · simp [Q,B,M,A,Function.comp_apply,mix,rowAx,scale,plus,hk,hl]

-- Only the third coarse register at width four may need this variant.
-- A second call to u restores the dirty scratch, including its old value.
private theorem codeDirty {m n d α y u G} {X : State m}
    (ha : 0<α) (ha' : α<1) (hX : ContinuousOn X seg) (hy : ∀t,X t y=t)
    (hw : Addable α n ({y}:Set (Fin m)) (fun t _=>t) u)
    (hG : GlobalApprox α 2 d (planeShear G))
    (j k : Fin m) (hjy : j≠y) (hky : k≠y) (hkj : k≠j)
    (hej : ∀t,X t j=0) :
    Tracks α m (2*n+d) seg X (plus X j (fun t => u t - G (u t))) := by
  apply Tracks.limit
  intro ε hε
  obtain ⟨δ,hδ,herr⟩ := small_drift hw.cont ((continuous_apply k).comp_continuousOn hX)
    (cont_of_shear hG) ε hε
  let A := plus X j (fun t=>1*u t)
  let M := mix j k δ
  let B := M ∘ A
  let Q := plus B j (fun t=>(-1)*G (B t k))
  let U := plus Q k (fun t=>(-1)*u t)
  let Z := scale U k δ⁻¹
  have hA : ContinuousOn A seg := continuousOn_plus hX j (continuousOn_const.mul hw.cont)
  have hB : ContinuousOn B seg := M.continuous_of_finiteDimensional.comp_continuousOn hA
  have hQ : ContinuousOn Q seg := continuousOn_plus hB j (continuousOn_const.mul
    ((cont_of_shear hG).comp_continuousOn ((continuous_apply k).comp_continuousOn hB)))
  have hU : ContinuousOn U seg := continuousOn_plus hQ k (continuousOn_const.mul hw.cont)
  have hQy (t) : Q t y=t := by
    simp [Q,B,Function.comp_apply,M,A,mix,rowAx,plus,hjy.symm,hky.symm,hy]
  have trA := trackAdd hX hy hw j hjy 1
  have trB := tracks_chain trA hA (Tracks.affine A M (α:=α) (w:=m))
  have trQ := tracks_chain trB hB (track_unary ha ha' k j hkj hB
    (fun _ _ => mem_univ _) (unary_global hG) (-1))
  have trU := tracks_chain trQ hQ (trackAdd hQ hQy hw k hky (-1))
  have tr := tracks_chain trU hU (track_scale α U k δ⁻¹)
  refine ⟨Z,tr.mono_depth (by omega),fun t ht l=>?_⟩
  have bk : B t k=δ*X t k+u t := by simp [B,Function.comp_apply,M,A,mix,rowAx,plus,hkj,hej]
  by_cases hl : l=j
  · subst l; have he := herr t ht
    simpa [Z,U,scale,plus,Q,bk,B,M,A,Function.comp_apply,mix,rowAx,hkj,hkj.symm,hej,
      sub_eq_add_neg,abs_sub_comm] using
      (show |u t + -G (δ * X t k + u t) - (u t + -G (u t))|<ε by
        rw [show u t + -G (δ*X t k+u t) - (u t + -G (u t))=G (u t)-G (δ*X t k+u t) by ring,
          abs_sub_comm]; exact he)
  · by_cases hk : l=k
    · subst l
      have he : δ⁻¹ * ((δ*X t k + u t) + -u t) = X t k := by
        rw [add_neg_cancel_right,inv_mul_cancel_left₀ hδ.ne']
      simpa only [Z,scale,U,plus,Q,if_pos rfl,ite_true,if_neg hkj,bk,neg_one_mul,he,sub_self,abs_zero] using hε
    · simpa [Z,U,Q,B,M,A,Function.comp_apply,mix,rowAx,scale,plus,hk,hl] using hε

private theorem unary_id' (α : ℝ) : Unary α 0 univ id := by
  refine ⟨continuousOn_id,fun K hK h => ?_⟩
  convert (ApproxOn.affine (K:=K) (w:=2) (α:=α) (aff2 1 0 0 1 1 0)) using 1
  funext x i; fin_cases i <;> simp [planeShear,vec2] <;> ring

private theorem packBroadcast {m n α y r} {X : State m} (hX : ContinuousOn X seg)
    (hy : ∀t,X t y=t) (hw : Addable α n ({y}:Set (Fin m)) (fun t _=>t) r)
    (S : Set (Fin m)) [DecidablePred (·∈S)] (i : Fin m) (hi : i∈S) (hyS : y∉S) :
    Tracks α m n seg X (fun t j=>if j∈S then X t j+r t else X t j) := by
  let A := bcast i S (-1)
  let B := bcast i S 1
  let R := A ∘ X
  let Q := plus R i (fun t=>1*r t)
  have hR : ContinuousOn R seg := A.continuous_of_finiteDimensional.comp_continuousOn hX
  have hRy (t) : R t y=t := by simp [R,A,bcast,rowAx,Function.comp_apply,hyS,hy]
  have hQ : ContinuousOn Q seg := continuousOn_plus hR i (continuousOn_const.mul hw.cont)
  have T := tracks_chain (tracks_chain (Tracks.affine X A (α:=α) (w:=m)) hR
    (trackAdd hR hRy hw i (ne_of_mem_of_not_mem hi hyS) 1)) hQ (Tracks.affine Q B)
  simp only [Nat.zero_add,Nat.add_zero] at T
  apply T.congr (eqOn_refl _ _)
  intro t ht; funext j
  by_cases hji : j=i
  · subst j; simp [A,B,R,Q,Function.comp_apply,bcast,rowAx,plus,hi]
  · by_cases hj : j∈S <;> simp [A,B,R,Q,Function.comp_apply,bcast,rowAx,plus,hji,hi,hj] <;> ring

/-- Encoded registers cost three waves, one call per output, and at width four
one extra call to restore the only dirty scratch. -/
theorem encoded_trace_efficient {m n d α} (hm : 4 ≤ m) (ha : 0<α) (ha' : α<1)
    (y : Fin m) (hy : y.val+1=m) (S : Set (Fin m)) [DecidablePred (·∈S)]
    (hS : ∀i:Fin m, i∈S ↔ i.val<3)
    (h B : ℝ) (γ : Fin m→ℝ) (p : Fin m→ℝ→ℝ) (hp : ∀ i, Unary α n seg (p i))
    (G : ℝ→ℝ) (hG : GlobalApprox α 2 d (planeShear G)) :
    let r := payload B (p y)
    let g := fun i => if i∈S then coarse h (γ i) G (p i) r else p i
    Tracks α m ((if m=4 then m+1 else m)*n+3*d) seg vec1 (filled y g m) ∧
      ContinuousOn (filled y g m) seg := by
  classical
  let R : State m := fun t _=>t
  let H : Set (Fin m) := {y}
  have atom (i : Fin m) : Addable α n H R (p i) :=
    addable_unary ha ha' y (by simp [H]) continuousOn_id (fun _ h => h) (hp i)
  have atId : Addable α 0 H R id :=
    addable_unary ha ha' y (by simp [H]) continuousOn_id (fun t _ => mem_univ t) (unary_id' α)
  let u := fun (i:Fin m) (t:ℝ)=> p i t/h-γ i
  have hu (i : Fin m) : Addable α n H R (u i) := by
    have hh := ((atom i).smul h⁻¹).sub (addable_const (α:=α) (S:=H) R (γ i))
    simpa [u,div_eq_mul_inv,mul_comm] using hh
  have hr : Addable α n H R (payload B (p y)) := by
    have hh := (addable_const (α:=α) (S:=H) R (1/4)).add (((atom y).sub atId).smul B⁻¹)
    change Addable α n H R (fun t => 1/4 + (p y t-t)/B)
    simpa [div_eq_mul_inv,mul_comm,Function.id_def] using hh
  let q := fun (i:Fin m) (t:ℝ) => if i∈S then u i t-G (u i t) else p i t
  have qc (i:Fin m) : ContinuousOn (q i) seg := by
    by_cases hi : i∈S
    · simpa only [q,if_pos hi] using (hu i).cont.sub ((cont_of_shear hG).comp_continuousOn (hu i).cont)
    · simpa only [q,if_neg hi] using (hp i).1
  let cost := fun a : ℕ => a*n + min a 3*d + (if m=4 ∧ 3≤a then n else 0)
  have build (a : ℕ) (hbd : a≤y.val) :
      Tracks α m (cost a) seg vec1 (filled y q a) := by
    induction a with
    | zero =>
      have hz : cost 0=0 := by simp [cost]
      rw [hz]
      apply (Tracks.affine vec1 (initAff y)).congr (eqOn_refl _ _)
      intro t ht; funext i; by_cases hi : i=y <;> simp [initAff,Function.comp_apply,filled,vec1,hi]
    | succ a ih =>
      let j : Fin m := ⟨a,by omega⟩
      have hj : j.val=a := rfl
      have hjy : j≠y := fun he => by have := congrArg Fin.val he; omega
      let X := filled y q a
      have hX : ContinuousOn X seg := filled_cont y q a (fun i _ => qc i)
      have hXy (t) : X t y=t := by simp [X,filled]
      have hXj (t) : X t j=0 := by simp [X,filled,hjy,hj]
      have prev := ih (by omega)
      have eqNext : EqOn (plus X j (q j)) (filled y q (a+1)) seg := by
        intro t ht; funext l
        by_cases he : l=j
        · subst l; simp [plus,hXj,filled,hjy,hj]
        · have hne : l.val≠a := fun hh => he (Fin.ext (hh.trans hj.symm))
          have heq : l.val<a+1 ↔ l.val<a := by omega
          simp [X,plus,filled,he,heq]
      by_cases hs : j∈S
      · have hj3 := (hS _).mp hs
        have eqcode : (fun t=>u j t-G (u j t))=q j := by funext t; simp [q,hs]
        by_cases hclean : a+1<y.val
        · let k : Fin m := ⟨a+1,by omega⟩
          have hk : k.val=a+1 := rfl
          have hkj : k≠j := fun h => by have := congrArg Fin.val h; omega
          have hky : k≠y := fun h => by have := congrArg Fin.val h; omega
          have hXk (t) : X t k=0 := by simp [X,filled,hky,hk]
          have step := codeClean ha ha' hX hXy (hu j) hG j k hjy hkj hXj hXk
          rw [eqcode] at step
          have tr := (tracks_chain prev hX step).congr (eqOn_refl _ _) eqNext
          apply tr.mono_depth
          have m1 : min a 3=a := Nat.min_eq_left (by omega)
          have m2 : min (a+1) 3=a+1 := Nat.min_eq_left (by omega)
          dsimp only [cost]; rw [m1,m2,Nat.add_mul,Nat.add_mul]
          split_ifs <;> simp only [Nat.one_mul] <;> omega
        · let k : Fin m := ⟨0,by omega⟩
          have hk : k.val=0 := rfl
          have hkj : k≠j := fun h => by have := congrArg Fin.val h; omega
          have hky : k≠y := fun h => by have := congrArg Fin.val h; omega
          have step := codeDirty ha ha' hX hXy (hu j) hG j k hjy hky hkj hXj
          rw [eqcode] at step
          have tr := (tracks_chain prev hX step).congr (eqOn_refl _ _) eqNext
          apply tr.mono_depth
          have h4 : m=4 := by omega
          have ha2 : a=2 := by omega
          simp [cost,h4,ha2,Nat.succ_mul] <;> omega
      · have ha3 : 3≤a := by have := (hS j).not.mp hs; omega
        have step := trackAdd hX hXy (atom j) j hjy 1
        have he : (fun t=>1*p j t)=q j := by funext t; simp [q,hs]
        rw [he] at step
        have tr := (tracks_chain prev hX step).congr (eqOn_refl _ _) eqNext
        apply tr.mono_depth
        have h1 := Nat.min_eq_right ha3
        have h2 := Nat.min_eq_right (show 3≤a+1 by omega)
        simp only [cost,h1,h2,Nat.succ_mul,ha3,show 3≤a+1 by omega,and_true]
        omega
  let i : Fin m := ⟨0,by omega⟩
  have hi : i∈S := (hS _).mpr (by simp [i])
  have hyS : y∉S := by intro h; have := (hS y).mp h; omega
  let X := filled y q y.val
  have hX : ContinuousOn X seg := filled_cont y q y.val (fun i _=>qc i)
  have hXy (t : ℝ) : X t y=t := by simp [X,filled]
  have step := packBroadcast hX hXy hr S i hi hyS
  have tr := tracks_chain (build y.val le_rfl) hX step
  let r := payload B (p y)
  let g := fun i => if i∈S then coarse h (γ i) G (p i) r else p i
  have eg : EqOn (fun t j=>if j∈S then X t j+r t else X t j) (filled y g m) seg := by
    intro t ht; funext j
    by_cases hj : j=y
    · subst j; simp [X,filled,hyS]
    · have hly : j.val<y.val := by have := j.isLt; have hn : j.val≠y.val := fun h=>hj (Fin.ext h); omega
      by_cases hjs : j∈S <;> simp [g,X,filled,hj,hjs,hly,q,u,coarse]
  dsimp only
  refine ⟨(tr.congr (eqOn_refl _ _) eg).mono_depth ?_,filled_cont _ _ _ ?_⟩
  · have hy3 : 3≤y.val := by omega
    dsimp only [cost]; rw [Nat.min_eq_right hy3]
    have hmn : y.val*n+n=m*n := by
      calc y.val*n+n=(y.val+1)*n := by simp [Nat.add_mul]
           _=m*n := congrArg (fun z:ℕ => z*n) hy
    by_cases hfour : m=4
    · rw [if_pos ⟨hfour,hy3⟩,if_pos hfour]
      simp only [Nat.add_mul,Nat.one_mul]; omega
    · rw [if_neg (fun h => hfour h.1),if_neg hfour]
      omega
  · intro j hj
    by_cases hjS : j∈S
    · simpa [g,hjS,coarse,u,r] using ((hu j).cont.sub
        ((cont_of_shear hG).comp_continuousOn (hu j).cont)).add hr.cont
    · simpa [g,hjS] using (hp j).1

end CW4.Upper
