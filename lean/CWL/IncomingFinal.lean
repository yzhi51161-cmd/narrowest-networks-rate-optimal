import CWL.SliceSemantics
import CWL.ArcMerge

noncomputable section
open CW4 MvPolynomial
namespace CWL.Geometry
variable {σ : Type*} {m : ℕ}
variable {old : Fin m→PWire σ} {rows : Fin 2→PRow σ}
variable {ends : Fin 2→HomPoint σ} {u : σ→ℝ}

/-- Two different consecutive pairs in a sorted list do not overlap except
at endpoints. This applies even if the list has duplicate geometric points. -/
theorem distinct_pairs_separated {A : Type*} (time : A→ℝ) {ls : List A} {p q : A×A}
    (hs : ls.Pairwise (fun a b=> time a≤time b))
    (hp : p∈seedPairs ls) (hq : q∈seedPairs ls) (hne : p≠q) :
    time p.2≤time q.1 ∨ time q.2≤time p.1 := by
  induction ls with
  | nil => simp [seedPairs] at hp
  | cons a ls ih =>
    cases ls with
    | nil => simp [seedPairs] at hp
    | cons b ls =>
      have htail := (List.pairwise_cons.mp hs).2
      have hmin (c : A) (hc : c∈ b::ls) : time b≤time c := by
        rcases List.mem_cons.mp hc with rfl|hc
        · exact le_rfl
        · exact (List.pairwise_cons.mp htail).1 _ hc
      simp only [seedPairs,List.mem_cons] at hp hq
      rcases hp with rfl|hp
      · rcases hq with rfl|hq
        · exact False.elim (hne rfl)
        · left; exact hmin _ (seedPairs_mem hq).1
      · rcases hq with rfl|hq
        · right; exact hmin _ (seedPairs_mem hp).1
        · exact ih htail hp hq

theorem seedPath_inner_is_cut (e : SeedEdge m)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b)
    {p : SeedID m} (hp : p∈seedPath old rows ends u e)
    (ht : 0<seedTime old rows ends u e p ∧ seedTime old rows ends u e p<1) :
    ∃ j : Fin 2, p=cutSeed e.carrier j ∧ strictCross old rows ends u e j := by
  classical
  have ha : p≠e.a := by rintro rfl; simpa [seedTime_a] using ht.1
  have hb : p≠e.b := by rintro rfl; simpa [seedTime_b e hne] using ht.2
  unfold seedPath at hp
  split at hp
  · rename_i h0
    split at hp
    · rename_i h1
      split at hp
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with h|h|h|h
        · exact False.elim (ha h)
        · exact ⟨0,h,h0⟩
        · exact ⟨1,h,h1⟩
        · exact False.elim (hb h)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with h|h|h|h
        · exact False.elim (ha h)
        · exact ⟨1,h,h1⟩
        · exact ⟨0,h,h0⟩
        · exact False.elim (hb h)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h
      · exact False.elim (ha h)
      · exact ⟨0,h,h0⟩
      · exact False.elim (hb h)
  · split at hp
    · rename_i h1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h
      · exact False.elim (ha h)
      · exact ⟨1,h,h1⟩
      · exact False.elim (hb h)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      exact False.elim (hp.elim ha hb)

theorem digit_straddle {a b r t z : ℝ} (h : Opposite a b)
    (hz : affineOnPair a b z=0) (hr : r<z) (ht : z<t) :
    digit (affineOnPair a b r) ≠ digit (affineOnPair a b t) := by
  rcases h with h|h
  · have hpos : 0<b-a := by linarith [h.1,h.2]
    have hn : affineOnPair a b r < 0 := by
      unfold affineOnPair at *
      nlinarith only [hz,mul_pos (sub_pos.mpr hr) hpos]
    have hp : 0 < affineOnPair a b t := by
      unfold affineOnPair at *
      nlinarith only [hz,mul_pos (sub_pos.mpr ht) hpos]
    simp [digit,hn,hp,not_lt.mpr hn.le]
  · have hpos : 0<a-b := by linarith [h.1,h.2]
    have hp : 0 < affineOnPair a b r := by
      unfold affineOnPair at *
      nlinarith only [hz,mul_pos (sub_pos.mpr hr) hpos]
    have hn : affineOnPair a b t < 0 := by
      unfold affineOnPair at *
      nlinarith only [hz,mul_pos (sub_pos.mpr ht) hpos]
    simp [digit,hn,hp,not_lt.mpr hn.le]

def midTime (old : Fin m→PWire σ) (rows : Fin 2→PRow σ) (ends : Fin 2→HomPoint σ)
    (u : σ→ℝ) (e : SeedEdge m) (p : SeedID m × SeedID m) :=
  (seedTime old rows ends u e p.1+seedTime old rows ends u e p.2)/2

theorem seedTrit_mid (e : SeedEdge m) (p : SeedID m × SeedID m) (j : Fin 2)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b)
    (hp : p ∈ seedPairs (seedPath old rows ends u e)) :
    seedTrit old rows ends u p.1 p.2 j =
      digit (gateInterp old rows ends u e j (midTime old rows ends u e p)) := by
  have ⟨h0,h1⟩ := seedPairs_mem hp
  have h := (seedPair_interior_digit e p.1 p.2 ha hb hne hp (1/2) (by norm_num) j).symm
  rw [(seedPath_points e ha hb hne p.1 h0).2,(seedPath_points e ha hb hne p.2 h1).2] at h
  simp only [edgeAt,interp_assoc] at h
  have he : (1-(1/2:ℝ))*seedTime old rows ends u e p.1+(1/2:ℝ)*seedTime old rows ends u e p.2 =
      midTime old rows ends u e p := by unfold midTime; ring
  rw [he] at h
  change seedTrit old rows ends u p.1 p.2 j =
    digit ((rows j).apply u (edgeAt old rows ends u e (midTime old rows ends u e p))) at h
  rw [gateAt_interp] at h
  exact h

theorem seedTrit_bound (p q : SeedID m) (j : Fin 2) : seedTrit old rows ends u p q j < 3 := by
  unfold seedTrit; split <;> (try split) <;> decide

/-- Among genuine positive-length pieces of one old maximal edge, origin is
injective: two different pieces straddle a strictly crossed gate, so at
least one trit differs. A collapsed simultaneous-root interval cannot be
mistaken for a genuine piece. -/
theorem source_unique (e : SeedEdge m) (p q : SeedID m × SeedID m)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b)
    (hp : p∈seedPairs (seedPath old rows ends u e)) (hq : q∈seedPairs (seedPath old rows ends u e))
    (hposp : seedTime old rows ends u e p.1<seedTime old rows ends u e p.2)
    (hposq : seedTime old rows ends u e q.1<seedTime old rows ends u e q.2)
    (hsource : (makeSeedTag old rows ends u e p).origin=(makeSeedTag old rows ends u e q).origin) :
    p=q := by
  classical
  let t := seedTime old rows ends u e
  have ht (p : SeedID m × SeedID m) (hp : p∈seedPairs (seedPath old rows ends u e)) :
      t p.1 ∈ Set.Icc 0 1 ∧ t p.2 ∈ Set.Icc 0 1 :=
    ⟨(seedPath_points e ha hb hne _ (seedPairs_mem hp).1).1,
     (seedPath_points e ha hb hne _ (seedPairs_mem hp).2).1⟩
  have differ (v w : SeedID m × SeedID m)
      (hv : v∈seedPairs (seedPath old rows ends u e)) (hw : w∈seedPairs (seedPath old rows ends u e))
      (hvpos : t v.1<t v.2) (hwpos : t w.1<t w.2) (hsep : t v.2≤t w.1) :
      ∃ j : Fin 2, seedTrit old rows ends u v.1 v.2 j ≠ seedTrit old rows ends u w.1 w.2 j := by
    have hinner : 0<t v.2 ∧ t v.2<1 :=
      ⟨lt_of_le_of_lt (ht v hv).1.1 hvpos,lt_of_le_of_lt hsep (lt_of_lt_of_le hwpos (ht w hw).2.2)⟩
    obtain ⟨j,hj,hcross⟩ := seedPath_inner_is_cut e hne (seedPairs_mem hv).2 hinner
    have hc : t v.2=rootTime old rows ends u e j := by
      dsimp [t]; rw [hj,seedTime_cut e j hcross ha hb hne]
    have hr : midTime old rows ends u e v < rootTime old rows ends u e j := by
      rw [← hc]; change (t v.1+t v.2)/2<t v.2; linarith only [hvpos]
    have hs : rootTime old rows ends u e j < midTime old rows ends u e w := by
      rw [← hc]; change t v.2<(t w.1+t w.2)/2; linarith only [hwpos,hsep]
    refine ⟨j,?_⟩
    rw [seedTrit_mid e v j ha hb hne hv,seedTrit_mid e w j ha hb hne hw]
    exact digit_straddle hcross (crossing_time e j hcross).2.2 hr hs
  by_contra hpq
  have hs := seedPath_sorted e ha hb hne
  have hh := distinct_pairs_separated t hs hp hq hpq
  have hsame : ∀ j : Fin 2, seedTrit old rows ends u p.1 p.2 j = seedTrit old rows ends u q.1 q.2 j := by
    have hp0 := seedTrit_bound (old:=old) (rows:=rows) (ends:=ends) (u:=u) p.1 p.2 0
    have hp1 := seedTrit_bound (old:=old) (rows:=rows) (ends:=ends) (u:=u) p.1 p.2 1
    have hq0 := seedTrit_bound (old:=old) (rows:=rows) (ends:=ends) (u:=u) q.1 q.2 0
    have hq1 := seedTrit_bound (old:=old) (rows:=rows) (ends:=ends) (u:=u) q.1 q.2 1
    simp only [makeSeedTag] at hsource
    intro j; fin_cases j
    · change seedTrit old rows ends u p.1 p.2 0 = seedTrit old rows ends u q.1 q.2 0
      omega
    · change seedTrit old rows ends u p.1 p.2 1 = seedTrit old rows ends u q.1 q.2 1
      omega
  rcases hh with hsep|hsep
  · obtain ⟨j,hj⟩ := differ p q hp hq hposp hposq hsep
    exact hj (hsame j)
  · obtain ⟨j,hj⟩ := differ q p hq hp hposq hposp hsep
    exact hj (hsame j).symm

#print axioms source_unique
end CWL.Geometry
open scoped BigOperators

noncomputable section
open Set
open CW4
namespace CWL

/-- Pull prescribed normalized segment locations back through a retained
geometric piece, including holes in its original input domain. Equal
geometric parameters use the same representative; endpoints are fixed. -/
theorem GeoPiece.exists_prescribed_pullback {z : ℝ→V 2} {a b : ℝ} (P : GeoPiece z a b)
    (hne : z a ≠ z b) :
    ∃ F : ℝ→ℝ, F 0=a ∧ F 1=b ∧ MonotoneOn F (Icc 0 1) ∧
      ∀ t∈Icc (0:ℝ) 1, F t∈P.domain ∧
        z (F t)=Geometry.interp (z a) (z b) t := by
  classical
  have hab : a≤b := (P.ordered P.first).2
  have hτ : P.τ a < P.τ b := by
    apply lt_of_le_of_ne (P.mono P.first P.last hab)
    intro he
    apply hne; rw [P.affine a P.first,P.affine b P.last,he]
  let τt := fun t : ℝ => (1-t)*P.τ a+t*P.τ b
  have hex (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ∃ x∈P.domain, P.τ x=τt t := by
    have ht' : τt t∈Icc (P.τ a) (P.τ b) := by
      constructor
      · dsimp [τt]; nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hτ.le)]
      · dsimp [τt]; nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hτ.le)]
    obtain ⟨x,hx,he⟩ := P.filled a P.first b P.last hab (τt t) ht'
    exact ⟨x,hx.1,he⟩
  let F : ℝ→ℝ := fun t =>
    if t=0 then a else if t=1 then b else
    if ht : t∈Icc (0:ℝ) 1 then (hex t ht).choose else a
  have hc (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : F t∈P.domain ∧ P.τ (F t)=τt t := by
    by_cases h0 : t=0
    · subst t; simp [F,τt,P.first]
    · by_cases h1 : t=1
      · subst t; simp [F,τt,P.last]
      · simp only [F,if_neg h0,if_neg h1,dif_pos ht]
        exact (hex t ht).choose_spec
  refine ⟨F,by simp [F],by simp [F],?_,?_⟩
  · intro r hr s hs hrs
    rcases lt_or_eq_of_le hrs with hlt|rfl
    · by_contra! hlt'
      have hM := P.mono (hc s hs).1 (hc r hr).1 hlt'.le
      rw [(hc s hs).2,(hc r hr).2] at hM
      dsimp [τt] at hM
      nlinarith only [hM,mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hτ)]
    · exact le_rfl
  · intro t ht
    refine ⟨(hc t ht).1,?_⟩
    rw [P.affine _ (hc t ht).1,P.affine a P.first,P.affine b P.last,(hc t ht).2]
    funext j; simp [τt,Geometry.interp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

namespace Geometry
/-- Transfer the symbolic seed times directly to old original inputs.
The same deterministic root selection is used for the geometric replay. -/
theorem prescribed_seed_pullback {σ : Type*} {m : ℕ}
    {old : Fin m→PWire σ} {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}
    {u : σ→ℝ} {z : ℝ→V 2} {a b : ℝ} (P : GeoPiece z a b) (e : SeedEdge m)
    (hA : seedValue old rows ends u e.a=z a) (hB : seedValue old rows ends u e.b=z b)
    (hon : seedOn old rows ends u e e.a) (hon' : seedOn old rows ends u e e.b)
    (hne : z a≠z b) :
    ∃ F : SeedID m→ℝ,
      F e.a=a ∧ F e.b=b ∧
      (seedPath old rows ends u e).Pairwise (fun p q=> F p≤F q) ∧
      (∀ p∈seedPath old rows ends u e, F p∈P.domain ∧
        z (F p)=seedValue old rows ends u p) ∧
      (∀ p q, seedTime old rows ends u e p = seedTime old rows ends u e q → F p=F q) := by
  obtain ⟨F,h0,h1,hM,hF⟩ := P.exists_prescribed_pullback hne
  have hne' : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b := by simpa [hA,hB] using hne
  let time := seedTime old rows ends u e
  refine ⟨fun p=>F (time p),?_,?_,?_,?_,?_⟩
  · change F (seedTime old rows ends u e e.a)=a
    rw [seedTime_a,h0]
  · change F (seedTime old rows ends u e e.b)=b
    rw [seedTime_b e hne',h1]
  · have hp := seedPath_sorted e hon hon' hne'
    -- Use the membership-aware strengthening to apply bounded-domain monotonicity.
    rw [List.pairwise_iff_getElem] at hp ⊢
    intro i j hi hj hij
    have hPi := seedPath_points e hon hon' hne' ((seedPath old rows ends u e)[i]) (List.getElem_mem _)
    have hPj := seedPath_points e hon hon' hne' ((seedPath old rows ends u e)[j]) (List.getElem_mem _)
    exact hM hPi.1 hPj.1 (hp i j hi hj hij)
  · intro p hp
    have he := seedPath_points e hon hon' hne' p hp
    have h := hF (time p) he.1
    refine ⟨h.1,?_⟩
    rw [h.2,he.2,edgeAt,hA,hB]
  · intro p q h; exact congrArg F h

/-- A physically prescribed subpiece satisfies the existing exact
geometry/ordered-chunk construction in its original input domain. -/
theorem prescribed_piece {σ : Type*} {m : ℕ}
    {old : Fin m→PWire σ} {rows : Fin 2→PRow σ} {ends : Fin 2→HomPoint σ}
    {u : σ→ℝ} {z : ℝ→V 2} {a b : ℝ} (P : GeoPiece z a b) (e : SeedEdge m)
    (hon : seedOn old rows ends u e e.a) (hon' : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b)
    (F : SeedID m→ℝ)
    (hF : ∀ p∈seedPath old rows ends u e, F p∈P.domain ∧ z (F p)=seedValue old rows ends u p)
    (hmono : (seedPath old rows ends u e).Pairwise (fun p q=> F p≤F q))
    (p q : SeedID m) (hpq : (p,q)∈seedPairs (seedPath old rows ends u e))
    (H : Set ℝ) (hi : InjOn z (P.domain \ H)) :
    let g := fun x j => max ((rows j).apply u (z x)) 0
    ∃ (Q : GeoPiece g (F p) (F q)) (C : OrderedChunk g H (F p) (F q)),
      Q.domain=P.domain∩Icc (F p) (F q) ∧ C.domain=Q.domain := by
  obtain ⟨hp,hq⟩ := seedPairs_mem hpq
  obtain ⟨hpu,hpv⟩ := hF p hp
  obtain ⟨hqu,hqv⟩ := hF q hq
  have hpq' : F p≤F q := pair_order hmono hpq
  let A : Fin 2→Fin 2→ℝ := fun i k=> MvPolynomial.eval u ((rows i).weight k)
  let b : Fin 2→ℝ := fun i=>MvPolynomial.eval u (rows i).bias
  let g : ℝ→V 2 := fun x i => (rows i).apply u (z x)
  have hg (x : ℝ) : g x=gateTwo A b (z x) := rfl
  let c := gateTwo A b P.base
  let d := gateTwo A 0 P.dir
  have hlin (x : ℝ) (hx : x∈P.domain) : g x=c+P.τ x•d := by
    rw [hg]; exact gateTwo_affine_on P A b x hx
  have hcoord (x : ℝ) (hx : x∈P.domain) (j : Fin 2) :
      g x j = c j+P.τ x*d j := by
    exact congrFun (hlin x hx) j
  have hs (j : Fin 2) : GateUniform (fun x => c j + P.τ x*d j) (P.domain∩Icc (F p) (F q)) := by
    have hn := seedPair_noCross e p q hon hon' hne hpq j
    have hends : ¬ Opposite (g (F p) j) (g (F q) j) := by
      change ¬ Opposite ((rows j).apply u (z (F p))) ((rows j).apply u (z (F q)))
      rw [hpv,hqv]; exact hn
    have hbds : (0≤g (F p) j ∧ 0≤g (F q) j) ∨
      (g (F p) j≤0 ∧ g (F q) j≤0) := by
      unfold Opposite at hends
      by_cases ha : 0≤g (F p) j <;> by_cases hb : 0≤g (F q) j
      · exact Or.inl ⟨ha,hb⟩
      · right; refine ⟨?_,le_of_not_ge hb⟩
        by_contra! hpos
        exact hends (Or.inr ⟨hpos,lt_of_not_ge hb⟩)
      · right; refine ⟨le_of_not_ge ha,?_⟩
        by_contra! hpos
        exact hends (Or.inl ⟨lt_of_not_ge ha,hpos⟩)
      · exact Or.inr ⟨le_of_not_ge ha,le_of_not_ge hb⟩
    rw [hcoord (F p) hpu j,hcoord (F q) hqu j] at hbds
    have hbetween (x : ℝ) (hx : x∈P.domain∩Icc (F p) (F q)) :
      (c j+P.τ (F p)*d j ≤ c j+P.τ x*d j ∧ c j+P.τ x*d j ≤ c j+P.τ (F q)*d j) ∨
      (c j+P.τ (F q)*d j ≤ c j+P.τ x*d j ∧ c j+P.τ x*d j ≤ c j+P.τ (F p)*d j) := by
      have h₀ := P.mono hpu hx.1 hx.2.1
      have h₁ := P.mono hx.1 hqu hx.2.2
      by_cases hd : 0≤d j
      · exact Or.inl ⟨add_le_add_left (mul_le_mul_of_nonneg_right h₀ hd) _,add_le_add_left (mul_le_mul_of_nonneg_right h₁ hd) _⟩
      · exact Or.inr ⟨add_le_add_left (mul_le_mul_of_nonpos_right h₁ (le_of_not_ge hd)) _,
          add_le_add_left (mul_le_mul_of_nonpos_right h₀ (le_of_not_ge hd)) _⟩
    rcases hbds with h|h
    · left; intro x hx
      rcases hbetween x hx with hb|hb
      · exact h.1.trans hb.1
      · exact h.2.trans hb.1
    · right; intro x hx
      rcases hbetween x hx with hb|hb
      · exact hb.2.trans h.2
      · exact hb.2.trans h.1
  exact P.uniform_relu H hpu hqu hpq' c d hlin hi hs


#print axioms GeoPiece.exists_prescribed_pullback
#print axioms prescribed_seed_pullback
#print axioms prescribed_piece
end Geometry
end CWL
