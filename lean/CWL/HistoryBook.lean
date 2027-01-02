import CWL.EventBook
import CWL.ProjectedLines
import CWL.CapacityBase

/-! Entire geometric history's polynomial-query catalogue. The list covers
source points, split images, output crossings and even base points of
degenerate carrier lines. No adaptation of the list to the parameter is used
once the two true endpoint mask words have been fixed. -/
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace CWL.Geometry
open MvPolynomial
variable {σ : Type*}

abbrev WireID (m n : ℕ) := Fin m ⊕ Fin n
abbrev HistPointID (m n : ℕ) := SeedID m ⊕ (EventID m n ⊕ WireID m n)
abbrev StageQuery (m n : ℕ) :=
  HistPointID m n ⊕ ((HistPointID m n × HistPointID m n × Fin 2) ⊕
  ((HistPointID m n × WireID m n) ⊕ ((HistPointID m n × Fin 2) ⊕
  ((WireID m n × Fin 2) ⊕ ((WireID m n × WireID m n) ⊕
  ((WireID m n × Fin 2) ⊕ (WireID m n × Fin 2)))))))

def historyWire {m n} (old : Fin m → PWire σ) (new : Fin n → PWire σ) :
    WireID m n → PWire σ := Sum.elim old new

def historyPoint {m n} (old : Fin m → PWire σ) (new : Fin n → PWire σ)
    (rows : Fin 2 → PRow σ) (ends : Fin 2 → HomPoint σ) :
    HistPointID m n → HomPoint σ
  | .inl i => seedAt old rows ends i
  | .inr (.inl i) => eventAt old new rows ends i
  | .inr (.inr i) => ⟨(historyWire old new i).base,1⟩

/-- This determinant vanishes precisely at incidence with a nondegenerate
wire when the tested homogeneous point has nonzero denominator. -/
def catalogueIncidence (p : HomPoint σ) (w : PWire σ) : P σ :=
  pCross (fun j => p.num j - p.den*w.base j) w.dir

/-- Homogeneous gate sign without division, by multiplying by the square
of the nonzero denominator. Degeneracy is tested separately. -/
def gateSignTest (p : HomPoint σ) (r : PRow σ) : P σ := homGateNum r p * p.den

def stagePoly {m n} (old : Fin m → PWire σ) (new : Fin n → PWire σ)
    (rows : Fin 2 → PRow σ) (ends : Fin 2 → HomPoint σ) :
    StageQuery m n → P σ
  | .inl p => (historyPoint old new rows ends p).den
  | .inr (.inl (p,q,j)) => orderTest (historyPoint old new rows ends p) (historyPoint old new rows ends q) j
  | .inr (.inr (.inl (p,w))) => catalogueIncidence (historyPoint old new rows ends p) (historyWire old new w)
  | .inr (.inr (.inr (.inl (p,j)))) => gateSignTest (historyPoint old new rows ends p) (rows j)
  | .inr (.inr (.inr (.inr (.inl (w,j))))) => (historyWire old new w).dir j
  | .inr (.inr (.inr (.inr (.inr (.inl (w,v)))))) => pDen (historyWire old new w) (historyWire old new v)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (w,j))))))) => cutDen (rows j) (historyWire old new w)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (w,j))))))) => cutBase (rows j) (historyWire old new w)

theorem seed_count (m : ℕ) : Fintype.card (SeedID m) = 2+m*m+2*m := by
  simp [SeedID]; ring

theorem point_count (m n : ℕ) : Fintype.card (HistPointID m n) =
    5*(2+m*m+2*m)+n*n+m+n := by
  simp [HistPointID, WireID, SeedID, EventID]; ring

theorem stage_count (m n : ℕ) :
    Fintype.card (StageQuery m n) =
      let p := Fintype.card (HistPointID m n)
      let w := Fintype.card (WireID m n)
      3*p+2*p*p+p*w+6*w+w*w := by
  simp only [StageQuery, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem stage_count_le (m n B : ℕ) (hB : 0<B) (hm : m ≤ 2*B) (hn : n ≤ 2*B) :
    Fintype.card (StageQuery m n) ≤ 65536*B^4 := by
  let p := Fintype.card (HistPointID m n)
  let w := Fintype.card (WireID m n)
  let q := 64*B^2
  have hB2 : B ≤ B^2 := by
    simpa using (Nat.pow_le_pow_right hB (by decide : 1≤2))
  have hB2' : 1 ≤ B^2 := Nat.pow_pos hB
  have hp : p ≤ q := by
    dsimp only [p,q]
    rw [point_count]
    have hm2 := Nat.mul_le_mul hm hm
    have hn2 := Nat.mul_le_mul hn hn
    nlinarith [hB2, hB2']
  have hw : w ≤ q := by
    simp only [w, WireID,Fintype.card_sum,Fintype.card_fin,q]
    nlinarith [hB2]
  have hs : p*p ≤ q*q := Nat.mul_le_mul hp hp
  have hw2 : w*w ≤ q*q := Nat.mul_le_mul hw hw
  have hpw : p*w ≤ q*q := Nat.mul_le_mul hp hw
  have hq : 0<q := by dsimp [q]; positivity
  have hqq : q ≤ q*q := by simpa [pow_two] using (Nat.pow_le_pow_right hq (by decide : 1≤2))
  rw [stage_count]
  change 3*p+2*p*p+p*w+6*w+w*w ≤ _
  dsimp only [q] at *
  nlinarith only [hp,hw,hs,hw2,hpw,hqq]

private theorem hpoint_mono {p : HomPoint σ} {d e : ℕ} (hp : p.degreeLE d)
    (h : d ≤ e) : p.degreeLE e := ⟨fun j => (hp.1 j).trans h,hp.2.trans h⟩

theorem historyWire_degree {m n d} {old : Fin m → PWire σ} {new : Fin n → PWire σ}
    (ho : ∀ i,(old i).degreeLE d) (hn : ∀ i,(new i).degreeLE (d+1))
    (w : WireID m n) : (historyWire old new w).degreeLE (d+1) := by
  cases w with
  | inl i => exact ⟨fun j => (ho i).1 j |>.trans (by omega),
                     fun j => (ho i).2 j |>.trans (by omega)⟩
  | inr i => exact hn i

theorem historyPoint_degree {m n d} {old : Fin m → PWire σ} {new : Fin n → PWire σ}
    {rows : Fin 2 → PRow σ} {ends : Fin 2 → HomPoint σ}
    (ho : ∀ i,(old i).degreeLE d) (hn : ∀ i,(new i).degreeLE (d+1))
    (hr : ∀ i,(rows i).degreeLE 1) (he : ∀ i,(ends i).degreeLE d)
    (p : HistPointID m n) : (historyPoint old new rows ends p).degreeLE (3*(d+1)+1) := by
  rcases p with seed | ev | wire
  · rcases seed with i | ⟨i,j⟩ | ⟨i,j⟩
    · exact hpoint_mono (he i) (by omega)
    · exact hpoint_mono (homOfCross_degree (ho i) (ho j)) (by omega)
    · exact hpoint_mono (gateCut_degree (hr j) (ho i)) (by omega)
  · exact event_degree ho hn hr he ev
  · constructor
    · exact fun j => ((historyWire_degree ho hn wire).1 j).trans (by omega)
    · simp [historyPoint]

theorem catalogueIncidence_degree {p : HomPoint σ} {w : PWire σ} {a b : ℕ}
    (hp : p.degreeLE a) (hw : w.degreeLE b) :
    (catalogueIncidence p w).totalDegree ≤ a+2*b := by
  have h' : P2.degreeLE (fun j => p.num j-p.den*w.base j : P2 σ) (a+b) := by
    intro j
    apply (totalDegree_sub ..).trans
    exact max_le ((hp.1 j).trans (by omega))
      ((totalDegree_mul ..).trans (Nat.add_le_add hp.2 (hw.1 j)))
  exact (pCross_degree h' hw.2).trans (by omega)

theorem gateSign_degree {p : HomPoint σ} {r : PRow σ} {a b : ℕ}
    (hp : p.degreeLE a) (hr : r.degreeLE b) :
    (gateSignTest p r).totalDegree ≤ 2*a+b := by
  have h₁ : (homGateNum r p).totalDegree ≤ b+a := by
    apply (totalDegree_add ..).trans
    exact max_le ((totalDegree_mul ..).trans (Nat.add_le_add hr.2 hp.2)) (dotP_degree hr.1 hp.1)
  have hh := hp.2
  exact (totalDegree_mul ..).trans (by omega)

theorem cutBase_degree {r : PRow σ} {w : PWire σ} {a b : ℕ} (hr : r.degreeLE a)
    (hw : w.degreeLE b) : (cutBase r w).totalDegree ≤ a+b := by
  apply (totalDegree_add ..).trans
  exact max_le (dotP_degree hr.1 hw.1) (hr.2.trans (by omega))

theorem stage_degree {m n d} {old : Fin m → PWire σ} {new : Fin n → PWire σ}
    {rows : Fin 2 → PRow σ} {ends : Fin 2 → HomPoint σ}
    (ho : ∀ i,(old i).degreeLE d) (hn : ∀ i,(new i).degreeLE (d+1))
    (hr : ∀ i,(rows i).degreeLE 1) (he : ∀ i,(ends i).degreeLE d)
    (k : StageQuery m n) : (stagePoly old new rows ends k).totalDegree ≤ 12*d+16 := by
  have hp := historyPoint_degree ho hn hr he
  have hw := historyWire_degree ho hn
  rcases k with p | ⟨p,q,j⟩ | ⟨p,w⟩ | ⟨p,j⟩ | ⟨w,j⟩ | ⟨w,v⟩ | ⟨w,j⟩ | ⟨w,j⟩
  · exact (hp p).2.trans (by omega)
  · exact (orderTest_degree (hp p) (hp q) j).trans (by omega)
  · exact (catalogueIncidence_degree (hp p) (hw w)).trans (by omega)
  · exact (gateSign_degree (hp p) (hr j)).trans (by omega)
  · exact ((hw w).2 j).trans (by omega)
  · exact (pCross_degree (hw w).2 (hw v).2).trans (by omega)
  · exact (dotP_degree (hr j).1 (hw w).2).trans (by omega)
  · exact (cutBase_degree (hr j) (hw w)).trans (by omega)

abbrev EndpointMask (L : ℕ) := Fin 2 → CWL.Mask 2 L
abbrev HistoryIndex (L : ℕ) := Σ d : Fin (L+1), StageQuery (2*d.val+1) (2*d.val+3)

def globalWire (L d : ℕ) (i : Fin (2*d+1)) : PWire (CWL.Coord 2 L) :=
  (lineCatalog L d).get ⟨i.val, by rw [lineCatalog_size]; exact i.isLt⟩

theorem globalWire_degree (L d : ℕ) (i : Fin (2*d+1)) :
    (globalWire L d i).degreeLE d := by
  apply lineCatalog_degree
  exact List.get_mem ..

def globalRows (L d : ℕ) (j : Fin 2) : PRow (CWL.Coord 2 L) :=
  ⟨fun i => X (CWL.tick L d,j,some i), X (CWL.tick L d,j,none)⟩

def globalEnds {L : ℕ} (E : EndpointMask L) (d : ℕ) (i : Fin 2) :
    HomPoint (CWL.Coord 2 L) :=
  ⟨CWL.branch 0 (E i) (CWL.inputTwo (i.val:ℝ)) d,1⟩

theorem globalEnds_degree {L} (E : EndpointMask L) (d : ℕ) (i : Fin 2) :
    (globalEnds E d i).degreeLE d := by
  exact ⟨fun j => CWL.branch_degree _ _ _ _ _,by simp [globalEnds]⟩

/-- The extra dummy output stage can only make the count larger. -/
def historyPoly {L : ℕ} (E : EndpointMask L) (k : HistoryIndex L) : CWL.Poly 2 L :=
  stagePoly (globalWire L k.1.val) (fun i => globalWire L (k.1.val+1) (Fin.cast (by omega) i))
    (globalRows L k.1.val) (globalEnds E k.1.val) k.2

theorem history_degree {L : ℕ} (E : EndpointMask L) (k : HistoryIndex L) :
    (historyPoly E k).totalDegree ≤ 12*L+16 := by
  have h := stage_degree (d := k.1.val)
    (fun i => globalWire_degree L _ i)
    (fun i => globalWire_degree L (k.1.val+1) (Fin.cast (by omega) i))
    (rows := globalRows L k.1.val) (ends := globalEnds E k.1.val)
    (fun j => ⟨by intro i; simp [globalRows],by simp [globalRows]⟩)
    (globalEnds_degree E k.1.val) k.2
  exact h.trans (by have := k.1.isLt; omega)

theorem history_count (L : ℕ) : Fintype.card (HistoryIndex L) ≤ 65536*(L+2)^5 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i : Fin (L+1), (65536*(L+2)^4) := Finset.sum_le_sum fun i _ =>
      stage_count_le _ _ (L+2) (by omega)
        (by have := i.isLt; omega) (by have := i.isLt; omega)
    _ = (L+1)*(65536*(L+2)^4) := by simp
    _ ≤ (L+2)*(65536*(L+2)^4) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem endpoint_count (L : ℕ) : Fintype.card (EndpointMask L) = 2^(4*L) := by
  have h : Fintype.card (EndpointMask L) = ((2^2)^L)^2 := by simp [EndpointMask, CWL.Mask]
  rw [h, ← pow_mul, ← pow_mul]; congr 1; ring

#print axioms stage_degree
#print axioms history_degree
#print axioms history_count
#print axioms endpoint_count
end CWL.Geometry
