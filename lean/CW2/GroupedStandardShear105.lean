import CW2.GroupPrepare105
import CW2.MatchedAssembly
import CW2.RecordedRows
import CW2.RecordedMatchedInverse
import CW2.MergeCoarse2
import CW2.TableValue
import CW2.ScaleTarget

noncomputable section
namespace CW2

private theorem grouped_old_table_value105 (h : ℝ) (R s : ℕ) (rows : ℕ→ℕ→ℝ) (i : ℕ) (p : ℝ) :
    scannerValue ((Table.build h R 0 rows).map (CW2.specOf s)) 0 i p =
      Table.direction i * Dyadic.rowDetails h R 0 (rows i) p := by
  have hr := Table.reconstruct h R 0 rows i p
  simp only [pow_zero,div_one] at hr
  simpa [scannerValue,List.map_map,Function.comp_def,ScanSpec.value,CW2.specOf,bitPlane,CellPass.value] using hr

theorem grouped_standard_shear105 (f : ℝ→ℝ) (R m s : ℕ) (hm : m+1≤2^s)
    (hs : 0<s) (hs' : s≤R+7) {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ApproximatesShear α (22*(m+1)-20+780*2^R)
      (Physical.standardTarget f R m).run := by
  let P : ℝ := 4*2^R
  let D := Physical.span R m
  let rows := Physical.sample f P D
  let h : ℝ := (1/D)^2
  let groups := Grouped.concreteGroups h R rows
  let G := globalCoarse2 ((2:ℝ)^(R+1)) (coarseNodes R rows) m
  let J := coarseJoin ((2:ℝ)^(R+1)) (coarseNodes R rows) m
  let M := coarseMid ((2:ℝ)^(R+1)) (coarseNodes R rows) m
  let tgt := Physical.standardTarget f R m
  let U := Grouped.concreteValue h R rows
  let old := (Table.build h R 0 rows).map (CW2.specOf s)
  let lip := scannerLip old
  have haold : ∀ t ∈ old, 0<t.scale := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have ha := (Table.build_geometry h R 0 rows hp).2.1
    change 0<p.scale
    linarith
  have hsold : ∀ i, ∀ t ∈ old, ∀ j < t.blocks, |t.signs i j|≤1 := by
    intro i t ht j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    change |p.sign i j|≤1
    unfold CellPass.sign; split_ifs <;> norm_num
  have hlip : 0≤lip := scannerLip_nonneg _ haold
  have hLip : ∀ i ≤ m, ∀ p q, |U i p-U i q|≤lip*|p-q| := by
    intro i hi p q
    dsimp [U,Grouped.concreteValue,lip]
    rw [←grouped_old_table_value105 h R s rows i p,←grouped_old_table_value105 h R s rows i q]
    exact scanner_value_lip old i p q haold (hsold i)
  have hcore : ∀ i ≤ m, ∀ x : ℝ, startX P i≤D*x → D*x≤startX P i+P →
      tgt.run x=G.run (D*x)+turnSign i*U i (startP P i+turnSign i*(D*x-startX P i)) := by
    intro i hi x hx hx'
    have t1 := targetSpline_core h R m i rows D x hi hx hx'
    have t2 := globalCoarse_row R m i rows hi (D*x) hx hx'
    change tgt.run x=Dyadic.rowSpline h R 0 (rows i) (rowPhase P i (D*x)) at t1
    change G.run (D*x)=Dyadic.baseRow R (rows i) (rowPhase P i (D*x)) at t2
    rw [t1,t2,Dyadic.rowSplit]
    change _ = _ + turnSign i * (Table.direction i * Dyadic.rowDetails h R 0 (rows i) (rowPhase P i (D*x)))
    rw [←turnSign_eq_direction]
    rcases turnSign_cases i with e|e <;> simp [e]
  have hgap : ∀ i < m, ∀ x : ℝ, startX P i+P≤D*x → D*x≤startX P (i+1) →
      tgt.run x=G.run (D*x) := by
    intro i hi x hx hx'
    exact targetSpline_gap h R m i rows D x hx hx'
  have hp : 0<P := by dsimp [P]; positivity
  have hD : 0<D := Physical.span_pos R m
  have hspan : D=startX P m+P := rfl
  obtain ⟨B,hB,d0,hd0,hQ,hclose,hstrict⟩ := Grouped.codeBank_exists ha hb s m hs hm groups
  let C := Grouped.concreteCodes B hB s h R rows
  have hprep := Grouped.prepareConcrete105 ha hb B hB h R s m rows hs' lip hlip
  have hPa : P=2*(2:ℝ)^(R+1) := by dsimp [P]; rw [pow_succ]; ring
  have hJrow : ∀ i ≤ m, ∃ v b : ℝ, ∀ X∈Set.Icc (startX P i) (startX P i+P), J.run X=v*X+b := by
    intro i hi
    rw [hPa]
    exact coarseJoin_row_affine (by positivity) _ _ _
  have hJgap : ∀ i < m, ∃ v b : ℝ, ∀ X∈Set.Icc (startX P i+P) (startX P (i+1)), J.run X=v*X+b := by
    intro i hi
    rw [hPa]
    exact coarseJoin_gap_affine (by positivity) _ _ _
  have hsplit : ∀ t, G.run t=J.run t+M.run t := coarse_split_eq _ _ _
  have hload : ∀ η > 0, (∀ i < m,C 0 i+η*P<C 0 (i+1)) →
      ∃ S : RowLoader α η P (C 0) m,
        ∀ Y ≥ 0, ∀ τ > 0, ∃ r > 0, ∀ ε > 0, ε<r →
          ∃ W : Reversible α, W.cost=3*m ∧
            ∀ X∈Set.Icc 0 (startX P m+P), ∀ y, |y|≤Y →
              dist (W.I (S.tail.net.F (X,ε*y))) (X,ε*(y+J.run X))≤ε*τ := by
    intro η hη hC
    obtain ⟨S,rec,hTimes⟩ := Matched.recorded_rowLoader_exists ha hb hη hp (C 0) m hC
    refine ⟨S,?_⟩
    exact Matched.recorded_matched_inverse ha hb hp rec hTimes J.run hJrow hJgap
  have hc0 := Grouped.assemble_grouped_matched ha hb m P D d0 hp hD hd0 hspan
      (fun i => Readout.pack (Readout.address s i) 0) C hQ hclose G J M hsplit hload U tgt.run
      (780*2^R) lip hlip hLip hcore hgap hprep
  intro K hk hdom δ hδ
  obtain ⟨N,hN,hE⟩ := hc0 K hk hdom δ hδ
  have hG : M.knots.length=m+1 := coarseMid_length _ _ _
  exact ⟨N,hN.trans (by rw [hG]; omega),hE⟩

end CW2
