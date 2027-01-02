import CW2.GroupPrepare
import CW2.GroupDepth105

noncomputable section
namespace CW2.Grouped
open CW2.Dyadic

private theorem sum_range7_list105 {M : Type*} [AddCommMonoid M] (f : ℕ→M) :
    ∑ g∈Finset.range 7,f g=((List.range 7).map f).sum := by
  norm_num [Finset.sum_range_succ,List.range_succ,List.map_append,List.sum_append,add_assoc]

/-- Concrete preparation: all local reader and compiler certificates come
from the seven re-indexed sublists, and the one signed static spline is
certified directly by the two-family identity. -/
theorem prepareConcrete105 {α : ℝ} (ha : 0 < α) (hb : α <1)
    (B : ℝ) (hB : 8 ≤ B) (h : ℝ) (R s m : ℕ) (rows : ℕ→ℕ→ℝ)
    (hs : s ≤ R+7) (lip : ℝ) (hlip : 0 ≤ lip) (δ : ℝ) (hd : 0 < δ) :
    Nonempty (Prepared α (4*(2:ℝ)^R) δ lip m (780*2^R)
      (concreteCodes B hB s h R rows) (concreteValue h R rows)) := by
  let C := concreteCodes B hB s h R rows
  let U := concreteValue h R rows
  let P : ℝ := 4*2^R
  let groups := concreteGroups h R rows
  let specs := fun g => (groups g).map (specOf B hB s)
  obtain ⟨E,hE,hstatic⟩ := GroupTable.corrected_error h R rows
  let γ := min ((1:ℝ)/8) (δ/(256*(E+lip+1)))
  have hden : 0 < E+lip+1 := by positivity
  have hg : 0 < γ := by dsimp [γ]; positivity
  have hg1 : γ <1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsmall : (E+lip+1)*γ ≤δ/256 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right ((1:ℝ)/8) (δ/(256*(E+lip+1)))) hden.le
    rw [show (E+lip+1)*(δ/(256*(E+lip+1)))=δ/256 by field_simp [hden.ne'] <;> ring] at h
    exact h
  have hγlip : lip*γ ≤δ/16 := by nlinarith [mul_nonneg hE hg.le]
  have hγE : E*γ ≤δ/128 := by nlinarith [mul_nonneg hlip hg.le]
  have hgeometry (g : ℕ) (p : CellPass) (hp : p∈groups g) :
      0 < p.blocks ∧ 1 ≤p.scale ∧ 3*p.scale/2 ≤p.offset ∧ p.offset ≤5*p.scale/2 ∧ edge p.scale p.blocks=P := by
    obtain ⟨h1,h2,h3,h4,he⟩ := GroupTable.group_geometry h R 0 rows g hp
    refine ⟨h1,h2,h3,h4,?_⟩
    dsimp [P,edge]; simp only [Nat.add_zero] at he
    linear_combination 4*he
  have hvalid (g : ℕ) : ∀ t∈specs g,t.Valid (m+1) P (C g) := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨h1,h2,h3,h4,h5⟩ := hgeometry g p hp
    exact valid_of_geometry hB s (GroupTable.groupRaw h R 0 rows g) (m+1) P hp h1 h2 h3 h4 h5
  have hpower (g : ℕ) : ∀ t∈specs g,t.blocks=2^t.blocks.log2 := by
    intro t ht; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨k,hk,he⟩ := GroupTable.group_power h R 0 rows g hp
    change p.blocks=2^p.blocks.log2
    rw [he,Nat.log2_two_pow]
  have hmax (g : ℕ) : ∀ t∈specs g,t.blocks ≤2^R := by
    intro t ht; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨k,hk,he⟩ := GroupTable.group_power h R 0 rows g hp
    change p.blocks ≤2^R
    rw [he]; exact Nat.pow_le_pow_right (by decide) hk
  have hnest (g : ℕ) : (specs g).Pairwise (Fusion.PassNested γ) :=
    Table.spec_markers_nested γ (GroupTable.group_pairwise h R 0 rows g) (specOf B hB s) (fun _=>rfl) (fun _=>rfl)
  have hgroup (g : ℕ) := prepareGroup ha hb (specs g) (m+1) (2^R) P γ (δ/128) (C g) hg hg1 (by positivity)
      (hvalid g) (hpower g) (hmax g) (hnest g)
  choose ps r hrad hAmp hCost hExp hComp hExt hRow using hgroup
  let limits := (List.range 7).map fun g => ((1:ℝ),r g)
  have hlim : ∀ v∈limits,0 < v.2 := by
    intro v hv
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
    exact hrad g
  obtain ⟨rad,hrad0,_,hrads⟩ := choose_small_scale limits hlim
  have hr : ∀g <7,rad ≤r g := by
    intro g hg
    have he := hrads (1,r g) (List.mem_map.mpr ⟨g,List.mem_range.mpr hg,rfl⟩)
    simpa using he.le
  let base := GroupTable.staticWord h R 0 γ
  obtain ⟨b,hbnd⟩ := ((isCompact_Icc (a:=-γ/2) (b:=P+γ/2)).image
      (continuous_abs.comp base.continuous)).bddAbove
  let A := max 0 b
  have hA : 0 ≤A := le_max_left _ _
  have hAm : ∀ g <7,0 ≤(ps g).amp := by
    intro g hg; rw [hAmp]; exact group_B_nonneg _
  have hAmLe (g : ℕ) (hg : g <7) : (ps g).amp ≤ampSum ps 7 := by
    unfold ampSum
    exact Finset.single_le_sum (fun j hj => hAm j (Finset.mem_range.mp hj)) (Finset.mem_range.mpr hg)
  have hCosts (g : ℕ) : (ps g).cost=((groups g).map (GroupTable.passCharge s)).sum+4*(2^R-1) := by
    rw [hCost]; dsimp [specs]
    simp only [List.map_map,Function.comp_def,cost_specOf]
  have hcost : costSum ps 7+2*base.knots.length ≤780*2^R := by
    rw [costSum,sum_range7_list105]
    have he : ((List.range 7).map fun g => (ps g).cost).sum=
        ((List.range 7).map fun g => ((groups g).map (GroupTable.passCharge s)).sum).sum+28*(2^R-1) := by
      simp only [hCosts]
      norm_num [List.range_succ,List.map_append,List.sum_append]
      omega
    rw [he]
    dsimp [base,groups,concreteGroups]
    rw [GroupTable.static_knots]
    have ht := GroupTable.table_budget105 h R s rows hs
    rw [pow_succ (2:ℕ) R]
    omega
  have hExpected (g i : ℕ) (p : ℝ) : (ps g).expected i p =
      ((groups g).map (fun t => GroupTable.altValue t γ i p+GroupTable.meanValue t γ p)).sum := by
    rw [hExp]; dsimp [specs]
    simp only [List.map_map,Function.comp_def,rawValue_specOf]
  refine ⟨{
    gamma := γ
    rad := rad
    bound := A
    specs := ps
    base := base
    gamma_pos := hg
    gamma_lt := hg1
    gamma_error := hγlip
    rad_pos := hrad0
    bound_nonneg := hA
    cost_bound := hcost
    amp_nonneg := hAm
    compiler := fun g _ ε => hComp g ε
    exterior := fun g _ q p ε hp => hExt g q p ε hp
    row := ?_
    static_bound := ?_
    static_exterior := ?_
    static_error := ?_ }⟩
  · intro g hg i hi q p ε hq hp hp' hε hbudget
    have he := mul_le_mul_of_nonneg_left (hAmLe g hg) hε
    exact hRow g i (by omega) q p ε (by linarith [hr g hg]) hp hp' hε (by linarith [hr g hg])
  · intro p hp hp'
    have he := hbnd (Set.mem_image_of_mem (fun x => |base.run x|) (show p∈Set.Icc (-γ/2) (P+γ/2) from ⟨hp,hp'⟩))
    exact he.trans (le_max_right _ _)
  · intro p hp
    exact GroupTable.static_outer h R 0 hg hg1 (by simpa [P] using hp)
  · intro i hi p hp hp'
    have he := hstatic i p γ hg hg1
    change |valueSum ps 7 i p+base.run p-U i p| ≤δ/128
    unfold valueSum
    simp only [hExpected]
    exact he.trans hγE

end CW2.Grouped
