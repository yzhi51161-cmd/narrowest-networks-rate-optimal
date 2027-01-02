import CW2.BatchAssemblyDetour
import CW2.BatchTemplate
import CW2.MarkerFusionTable
import CW2.MergeCoarse2
import CW2.TableScan
import CW2.TableValue
import CW2.ScaleTarget

noncomputable section
namespace CW2

theorem scanner_table_value (h : ℝ) (R s : ℕ) (rows : ℕ→ℕ→ℝ) (i : ℕ) (p : ℝ) :
    scannerValue ((Table.build h R 0 rows).map (specOf s)) 0 i p =
      Table.direction i * Dyadic.rowDetails h R 0 (rows i) p := by
  have hr := Table.reconstruct h R 0 rows i p
  simp only [pow_zero,div_one] at hr
  simpa [scannerValue,List.map_map,Function.comp_def,ScanSpec.value,specOf,bitPlane,CellPass.value] using hr

theorem approximates_mono {α : ℝ} {L L' : ℕ} {P : ℝ→ℝ}
    (h : ApproximatesShear α L P) (hle : L ≤ L') : ApproximatesShear α L' P := by
  intro K hk hdom δ hd
  obtain ⟨N,hN,hE⟩ := h K hk hdom δ hd
  exact ⟨N,hN.trans hle,hE⟩

theorem standard_shear (f : ℝ→ℝ) (R m s : ℕ) (hm : m+1≤2^s) {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ApproximatesShear α (12*(m+1)+Depth.scan s 0 R+52*2^R)
      (Physical.standardTarget f R m).run := by
  let P : ℝ := 4*2^R
  let D := Physical.span R m
  let rows := Physical.sample f P D
  let h : ℝ := (1/D)^2
  let tb := Table.build h R 0 rows
  let ps := tb.map (specOf s)
  let code := tableCodes s tb
  let G := globalCoarse2 ((2:ℝ)^(R+1)) (coarseNodes R rows) m
  let tgt := Physical.standardTarget f R m
  have hv : ∀ t∈ps, t.Valid (m+1) P code := by
    intro t ht
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := table_valid R s rows t ht
    exact ⟨h1,h2,h3,h4,h5,fun i hi j hj => h6 i (lt_of_lt_of_le hi hm) j hj,fun i hi j hj => h7 i (lt_of_lt_of_le hi hm) j hj,fun i hi j hj => h8 i (lt_of_lt_of_le hi hm) j hj⟩
  have hc : ∀ i < m, code i < code (i+1) := by
    intro i hi
    apply tableCodes_strict s tb i (i+1) (by omega)
    omega
  have hcore : ∀ i ≤ m, ∀ x : ℝ, startX P i ≤ D*x → D*x ≤ startX P i+P →
      tgt.run x=G.run (D*x)+turnSign i*scannerValue ps 0 i
        (startP P i+turnSign i*(D*x-startX P i)) := by
    intro i hi x hx hx'
    have t1 := targetSpline_core h R m i rows D x hi hx hx'
    have t2 := globalCoarse_row R m i rows hi (D*x) hx hx'
    change tgt.run x=Dyadic.rowSpline h R 0 (rows i) (rowPhase P i (D*x)) at t1
    change G.run (D*x)=Dyadic.baseRow R (rows i) (rowPhase P i (D*x)) at t2
    rw [t1,t2,Dyadic.rowSplit]
    change _ = _ + turnSign i*scannerValue ps 0 i (rowPhase P i (D*x))
    rw [show scannerValue ps 0 i (rowPhase P i (D*x)) =
      Table.direction i * Dyadic.rowDetails h R 0 (rows i) (rowPhase P i (D*x)) from scanner_table_value h R s rows i _,
      ←turnSign_eq_direction]
    rcases turnSign_cases i with e|e <;> simp [e]
  have hgap : ∀ i < m, ∀ x : ℝ, startX P i+P ≤ D*x → D*x ≤ startX P (i+1) →
      tgt.run x=G.run (D*x) := by
    intro i hi x hx hx'
    exact targetSpline_gap h R m i rows D x hx hx'
  have hp : 0 < P := by dsimp [P]; positivity
  have hD : 0 < D := Physical.span_pos R m
  have hspan : D=startX P m+P := rfl
  have hsup : ∀ γ, ∀ t∈ps, ∀ x∈(Batch.correction t γ).knots.map Prod.fst, x∈(Batch.template γ R 0).knots.map Prod.fst := by
    intro γ t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact Batch.build_static h γ R 0 s rows hp
  have hmmax : ∀ t∈ps, t.blocks≤2^R := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨_,ha,_,_,he⟩ := Table.build_geometry h R 0 rows hp
    have hmul := mul_le_mul_of_nonneg_left ha (show 0≤(p.blocks:ℝ) by positivity)
    rw [mul_one,he,add_zero] at hmul
    simpa [specOf] using (show p.blocks≤2^R by exact_mod_cast hmul)
  have hnested : ∀ γ, ps.Pairwise (Fusion.PassNested γ) := fun γ =>
    Table.spec_markers_nested γ (Table.build_pairwise h R 0 rows) (specOf s) (fun _ => rfl) (fun _ => rfl)
  have hc0 := CW2.Batch.assemble_scanner_detour ha hb m P D hp hD hspan ps code hv hc G
    (fun γ => Batch.template γ R 0) (24*2^R) tgt.run
    (2^R) hmmax hnested (fun γ => Batch.template_length γ R 0) hsup hcore hgap
  apply approximates_mono hc0
  have hG : G.knots.length=3*(m+1) := globalCoarse2_knots _ _ _
  have hcost : Batch.fusedScannerCost ps (2^R) ≤ Depth.scan s 0 R+4*2^R := by
    unfold Batch.fusedScannerCost
    dsimp [ps]
    rw [table_scanner_cost]
    exact Nat.add_le_add_right (Table.scan_bound h R 0 s rows) _
  rw [hG]
  omega

end CW2
