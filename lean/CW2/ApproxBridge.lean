import CW2.HingeWord
import CW4.Hinge
import CW4.Composition

noncomputable section
namespace CW2

/-- The two exact-width network descriptions denote the same ordinary
adjacent-layer networks, with identical fixed activations. -/
def pointVec (z : Point) : CW4.V 2 := CW4.vec2 z.1 z.2
def vecPoint (v : CW4.V 2) : Point := (v 0,v 1)

@[simp] theorem vecPoint_pointVec (z : Point) : vecPoint (pointVec z)=z := rfl
@[simp] theorem pointVec_vecPoint (v : CW4.V 2) : pointVec (vecPoint v)=v := by
  funext i; fin_cases i <;> rfl

theorem continuous_pointVec : Continuous pointVec := by
  apply continuous_pi; intro i; fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem continuous_vecPoint : Continuous vecPoint :=
  (continuous_apply 0).prodMk (continuous_apply 1)

def affineToVec (A : Affine) : CW4.Aff 2 2 :=
  CW4.aff2 A.a A.b A.u A.c A.d A.v

def toVecNet (α : ℝ) : Net → CW4.Net α 2 2
  | .out A => .out (affineToVec A)
  | .layer A N => .layer (affineToVec A) (toVecNet α N)

theorem toVecNet_eval (α : ℝ) (N : Net) (z : Point) :
    (toVecNet α N).eval (pointVec z) = pointVec (N.eval α z) := by
  induction N generalizing z with
  | out A => rfl
  | layer A N ih =>
    have h : CW4.act α (affineToVec A (pointVec z)) =
        pointVec (rho α (A.run z).1,rho α (A.run z).2) := by
      funext i; fin_cases i <;> rfl
    simp only [toVecNet,CW4.Net.eval,h,Net.eval,ih]

theorem toVecNet_width (α : ℝ) (N : Net) : CW4.ExactWidth 2 (toVecNet α N) := by
  induction N with
  | out A => simp [toVecNet,CW4.ExactWidth,CW4.Net.widths]
  | layer A N ih =>
    intro i hi
    simp only [toVecNet,CW4.Net.widths,List.mem_cons] at hi
    exact hi.elim id (ih i)

theorem toVecNet_depth (α : ℝ) (N : Net) : (toVecNet α N).depth=N.depth := by
  induction N with
  | out A => rfl
  | layer A N ih => simp [toVecNet,CW4.Net.depth,CW4.Net.widths,Net.depth] at *; omega

def vecToAffine (A : CW4.Aff 2 2) : Affine :=
  ⟨A.linear (CW4.vec2 1 0) 0,A.linear (CW4.vec2 0 1) 0,
   A.linear (CW4.vec2 1 0) 1,A.linear (CW4.vec2 0 1) 1,A 0 0,A 0 1⟩

theorem vecToAffine_run (A : CW4.Aff 2 2) (v : CW4.V 2) :
    (vecToAffine A).run (vecPoint v)=vecPoint (A v) := by
  have h : v=v 0 • CW4.vec2 1 0 + v 1 • CW4.vec2 0 1 := by
    funext i; fin_cases i <;> simp [CW4.vec2]
  have hlin : A.linear v=v 0 • A.linear (CW4.vec2 1 0)+v 1 • A.linear (CW4.vec2 0 1) := by
    conv_lhs => rw [h]
    rw [map_add,map_smul,map_smul]
  have hA := A.map_vadd (0 : CW4.V 2) v
  change A (v+0)=A.linear v+A 0 at hA
  rw [add_zero,hlin] at hA
  apply Prod.ext
  · simpa [vecToAffine,Affine.run,vecPoint,mul_comm] using (congrFun hA 0).symm
  · simpa [vecToAffine,Affine.run,vecPoint,mul_comm] using (congrFun hA 1).symm

/-- Dependent conversion handles only networks whose internal widths really
are two; no padding, skip connections, or altered activations are introduced. -/
def pointOf {i : ℕ} (hi : i=2) (v : CW4.V i) : Point :=
  (v (Fin.cast hi.symm 0),v (Fin.cast hi.symm 1))

private theorem fromVecNet_aux {α : ℝ} {i o : ℕ} (N : CW4.Net α i o)
    (hi : i=2) (ho : o=2) (hw : CW4.ExactWidth 2 N) :
    ∃ M : Net, M.depth=N.depth ∧ ∀ v, M.eval α (pointOf hi v)=pointOf ho (N.eval v) := by
  induction N with
  | @out i o A =>
    subst i; subst o
    exact ⟨.out (vecToAffine A),rfl,fun v => vecToAffine_run A v⟩
  | @layer i h o A tail ih =>
    have hh : h=2 := hw h (by simp [CW4.Net.widths])
    have hwt : CW4.ExactWidth 2 tail := fun j hj => hw j (by simp [CW4.Net.widths,hj])
    obtain ⟨M,hM,he⟩ := ih hh ho hwt
    subst i; subst h
    refine ⟨.layer (vecToAffine A) M,?_,?_⟩
    · simp [Net.depth,CW4.Net.depth,CW4.Net.widths] at *; omega
    · intro v
      have ha := vecToAffine_run A v
      change M.eval α (rho α ((vecToAffine A).run (vecPoint v)).1,
        rho α ((vecToAffine A).run (vecPoint v)).2)=pointOf ho (tail.eval (CW4.act α (A v)))
      rw [ha]
      exact he (CW4.act α (A v))

theorem fromVecNet {α : ℝ} (N : CW4.Net α 2 2) (hw : CW4.ExactWidth 2 N) :
    ∃ M : Net, M.depth=N.depth ∧ ∀ v, M.eval α (vecPoint v)=vecPoint (N.eval v) :=
  fromVecNet_aux N rfl rfl hw

/-- Compact-uniform closure, with depth fixed before tolerance and compact set. -/
def liftPoint (F : Point → Point) : CW4.V 2 → CW4.V 2 := pointVec ∘ (F ∘ vecPoint)
def ApproxCompiles (α : ℝ) (d : ℕ) (F : Point → Point) : Prop :=
  CW4.GlobalApprox α 2 d (liftPoint F)

theorem ApproxCompiles.continuous {α : ℝ} {d : ℕ} {F : Point → Point}
    (h : ApproxCompiles α d F) : Continuous F := by
  have hh : Continuous (vecPoint ∘ (liftPoint F ∘ pointVec)) :=
    continuous_vecPoint.comp (h.1.comp continuous_pointVec)
  simpa [liftPoint,Function.comp_def] using hh

theorem approxCompiles_of_compiles {α : ℝ} {d : ℕ} {F : Point → Point}
    (h : Compiles α d F) (hc : Continuous F) : ApproxCompiles α d F := by
  refine ⟨continuous_pointVec.comp (hc.comp continuous_vecPoint),fun K hK ε hε => ?_⟩
  obtain ⟨N,hd,he⟩ := h (vecPoint '' K) (hK.image continuous_vecPoint)
  refine ⟨toVecNet α N,toVecNet_width α N,by simpa [toVecNet_depth] using hd,?_⟩
  intro v hv j
  have hh := toVecNet_eval α N (vecPoint v)
  rw [pointVec_vecPoint,he ⟨v,hv,rfl⟩] at hh
  simpa [hh,liftPoint] using hε

theorem approxCompiles_mono {α : ℝ} {a b : ℕ} {F : Point → Point}
    (h : ApproxCompiles α a F) (hab : a≤b) : ApproxCompiles α b F :=
  ⟨h.1,fun K hK => (h.2 K hK).mono_depth hab⟩

theorem approxCompiles_seq {α : ℝ} {a b : ℕ} {F G : Point → Point}
    (hF : ApproxCompiles α a F) (hG : ApproxCompiles α b G) :
    ApproxCompiles α (a+b) (G ∘ F) := by
  have he : liftPoint (G ∘ F)=liftPoint G ∘ liftPoint F := by
    funext v; simp [liftPoint,Function.comp_apply]
  rw [ApproxCompiles,he]
  exact CW4.GlobalApprox.comp hF hG

theorem ApproxCompiles.actual {α : ℝ} {d : ℕ} {F : Point → Point}
    (h : ApproxCompiles α d F) (K : Set Point) (hK : IsCompact K) (ε : ℝ) (hε : 0<ε) :
    ∃ N : Net, N.depth≤d ∧ ∀ z ∈ K,
      |(N.eval α z).1-(F z).1|<ε ∧ |(N.eval α z).2-(F z).2|<ε := by
  obtain ⟨N,hw,hd,hn⟩ := h.2 (pointVec '' K) (hK.image continuous_pointVec) ε hε
  obtain ⟨M,hm,he⟩ := fromVecNet N hw
  refine ⟨M,hm.trans_le hd,fun z hz => ?_⟩
  have h1 := hn (pointVec z) ⟨z,hz,rfl⟩ 0
  have h2 := hn (pointVec z) ⟨z,hz,rfl⟩ 1
  have hM := he (pointVec z)
  rw [vecPoint_pointVec] at hM
  rw [hM]
  exact ⟨by simpa [liftPoint,vecPoint,pointVec] using h1,
    by simpa [liftPoint,vecPoint,pointVec] using h2⟩

theorem approxCompiles_of_globalY {α : ℝ} {d : ℕ} {g : ℝ→ℝ}
    (h : CW4.GlobalApprox α 2 d (CW4.planeShear g)) : ApproxCompiles α d (shearY g) := h

theorem approxCompiles_of_globalX {α : ℝ} {d : ℕ} {g : ℝ→ℝ}
    (h : CW4.GlobalApprox α 2 d (CW4.planeShear g)) : ApproxCompiles α d (shearX g) := by
  let S := CW4.aff2 0 1 0 1 0 0
  have hS : CW4.GlobalApprox α 2 0 S :=
    ⟨S.continuous_of_finiteDimensional,fun _ _ => CW4.ApproxOn.affine S⟩
  have hh := (hS.comp h).comp hS
  have he : liftPoint (shearX g) = S ∘ CW4.planeShear g ∘ S := by
    funext x; funext i; fin_cases i <;> simp [liftPoint,pointVec,vecPoint,shearX,S,Function.comp_apply]
  unfold ApproxCompiles
  rw [he]
  simpa using hh

end CW2
