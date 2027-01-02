import CWL.SeedIncoming

noncomputable section
open CW4 MvPolynomial
namespace CWL.Geometry
variable {σ : Type*} {m : ℕ}
variable {old : Fin m → PWire σ} {rows : Fin 2 → PRow σ}
variable {ends : Fin 2 → HomPoint σ} {u : σ→ℝ}

def interp (a b : V 2) (r : ℝ) : V 2 := (1-r) • a+r • b

def edgeAt (old : Fin m→PWire σ) (rows : Fin 2→PRow σ)
    (ends : Fin 2→HomPoint σ) (u : σ→ℝ) (e : SeedEdge m) (r : ℝ) :=
  interp (seedValue old rows ends u e.a) (seedValue old rows ends u e.b) r

def gateInterp (old : Fin m→PWire σ) (rows : Fin 2→PRow σ)
    (ends : Fin 2→HomPoint σ) (u : σ→ℝ) (e : SeedEdge m) (j : Fin 2) (r : ℝ) :=
  (1-r)*endpointGate old rows ends u e.a j+r*endpointGate old rows ends u e.b j

def rootTime (old : Fin m→PWire σ) (rows : Fin 2→PRow σ)
    (ends : Fin 2→HomPoint σ) (u : σ→ℝ) (e : SeedEdge m) (j : Fin 2) :=
  let a := endpointGate old rows ends u e.a j
  let b := endpointGate old rows ends u e.b j
  a/(a-b)

theorem gateAt_interp (e : SeedEdge m) (j : Fin 2) (r : ℝ) :
    (rows j).apply u (edgeAt old rows ends u e r) = gateInterp old rows ends u e j r := by
  simp only [PRow.apply,edgeAt,interp,Pi.add_apply,Pi.smul_apply,smul_eq_mul,gateInterp,endpointGate]
  ring

theorem crossing_time (e : SeedEdge m) (j : Fin 2) (h : strictCross old rows ends u e j) :
    let r := rootTime old rows ends u e j
    0 < r ∧ r < 1 ∧ gateInterp old rows ends u e j r = 0 := by
  dsimp only [rootTime,gateInterp]
  unfold strictCross at h
  let a := endpointGate old rows ends u e.a j
  let b := endpointGate old rows ends u e.b j
  change 0 < a/(a-b) ∧ a/(a-b)<1 ∧ (1-a/(a-b))*a+a/(a-b)*b=0
  have hne : a-b ≠ 0 := by rcases h with h|h <;> dsimp [a,b] <;> linarith [h.1,h.2]
  refine ⟨?_,?_,?_⟩
  · rcases h with h|h
    · exact div_pos_of_neg_of_neg h.1 (by dsimp [a,b]; linarith [h.1,h.2])
    · exact div_pos h.1 (by dsimp [a,b]; linarith [h.1,h.2])
  · rcases h with h|h
    · apply (div_lt_iff_of_neg (show a-b<0 by dsimp [a,b]; linarith [h.1,h.2])).2
      dsimp [a,b]; linarith [h.1,h.2]
    · apply (div_lt_iff₀ (show 0<a-b by dsimp [a,b]; linarith [h.1,h.2])).2
      dsimp [a,b]; linarith [h.1,h.2]
  · field_simp [hne]; ring

theorem lineAt_interp (w : σ→ℝ) (c : PWire σ) (s t r : ℝ) :
    lineAt w c ((1-r)*s+r*t) = interp (lineAt w c s) (lineAt w c t) r := by
  funext j; simp [lineAt,interp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem cutSeed_point (e : SeedEdge m) (j : Fin 2)
    (h : strictCross old rows ends u e j)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b) :
    seedValue old rows ends u (cutSeed e.carrier j) =
      edgeAt old rows ends u e (rootTime old rows ends u e j) := by
  have hd := strictCross_cut_valid e j h ha hb
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  let r := rootTime old rows ends u e j
  have he : lineAt u (old e.carrier) ((1-r)*s+r*t) = edgeAt old rows ends u e r := by
    rw [lineAt_interp,hs,ht]; rfl
  have hz : (rows j).apply u (lineAt u (old e.carrier) ((1-r)*s+r*t)) = 0 := by
    rw [he,gateAt_interp]
    exact (crossing_time e j h).2.2
  funext i
  change (gateCut (rows j) (old e.carrier)).value u i = _
  exact (gateCut_correct u (rows j) (old e.carrier) hd hz i).trans (congrFun he i)

/-- Every inserted root is a genuine point on the previous carrier. -/
theorem cutSeed_on (e : SeedEdge m) (j : Fin 2)
    (h : strictCross old rows ends u e j)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b) :
    seedOn old rows ends u e (cutSeed e.carrier j) := by
  have hpoint := cutSeed_point e j h ha hb
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  let r := rootTime old rows ends u e j
  refine ⟨(1-r)*s+r*t,?_⟩
  rw [lineAt_interp,hs,ht,hpoint]; rfl

theorem affine_order_pos {a b r t : ℝ} (hab : a<b) :
    (1-r)*a+r*b ≤ (1-t)*a+t*b ↔ r≤t := by
  rw [show (1-r)*a+r*b = a+r*(b-a) by ring,
      show (1-t)*a+t*b = a+t*(b-a) by ring]
  exact add_le_add_iff_left a |>.trans (mul_le_mul_right (sub_pos.mpr hab))

theorem affine_order_neg {a b r t : ℝ} (hab : b<a) :
    (1-t)*a+t*b ≤ (1-r)*a+r*b ↔ r≤t := by
  rw [show (1-t)*a+t*b = a-t*(a-b) by ring,
      show (1-r)*a+r*b = a-r*(a-b) by ring]
  constructor
  · intro h
    exact (mul_le_mul_right (sub_pos.mpr hab)).mp (by linarith)
  · intro h
    have e := (mul_le_mul_right (sub_pos.mpr hab)).mpr h
    linarith

theorem cutOrder_iff_time (e : SeedEdge m) (h0 : strictCross old rows ends u e 0)
    (h1 : strictCross old rows ends u e 1)
    (ha : seedOn old rows ends u e e.a) (hb : seedOn old rows ends u e e.b)
    (hne : seedValue old rows ends u e.a ≠ seedValue old rows ends u e.b) :
    cutOrder old rows ends u e ↔ rootTime old rows ends u e 0 ≤ rootTime old rows ends u e 1 := by
  classical
  unfold cutOrder
  simp only [cutSeed_point e 0 h0 ha hb,cutSeed_point e 1 h1 ha hb,edgeAt,interp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · rename_i h; exact affine_order_pos h
  · rename_i h
    split
    · rename_i h'; exact affine_order_neg h'
    · rename_i h'
      split
      · rename_i h''; exact affine_order_pos h''
      · rename_i h''
        have he0 : seedValue old rows ends u e.a 0 = seedValue old rows ends u e.b 0 := by linarith
        have h1' : seedValue old rows ends u e.b 1 < seedValue old rows ends u e.a 1 := by
          apply lt_of_le_of_ne (le_of_not_gt h'')
          intro he
          apply hne; funext i; fin_cases i <;> [exact he0; exact he.symm]
        exact affine_order_neg h1'

#print axioms cutSeed_point
#print axioms cutOrder_iff_time
end CWL.Geometry
