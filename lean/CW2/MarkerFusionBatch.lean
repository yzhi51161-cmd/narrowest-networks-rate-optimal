import CW2.MarkerFusionCore
import CW2.BatchPlan

noncomputable section
namespace CW2.Batch

theorem rawChain_eq (α γ ε : ℝ) (pl : List Fast.PlannedPass) :
    Fusion.rawChain α γ ε pl = rawScanner pl α γ ε := by
  induction pl with
  | nil => rfl
  | cons t pl ih => simp only [Fusion.rawChain,rawScanner,List.map_cons,runWord,rawMap,ih,Function.comp_def]

def fusedScannerCost (ps : List ScanSpec) (mmax : ℕ) : ℕ :=
  (ps.map Fusion.passCost).sum+4*mmax

theorem compiles_scanner_fused {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (pl : List Fast.PlannedPass) (base : HingeSum) (γ ε : ℝ) (mmax : ℕ)
    (hmax : ∀ t∈pl, t.spec.blocks ≤ mmax)
    (hn : (pl.map Fast.PlannedPass.spec).Pairwise (Fusion.PassNested γ))
    (hs : ∀ t∈pl.map Fast.PlannedPass.spec, ∀ x∈(correction t γ).knots.map Prod.fst,
       x∈base.knots.map Prod.fst) :
    Compiles α (fusedScannerCost (pl.map Fast.PlannedPass.spec) mmax+2*base.knots.length)
      (scanner pl base α γ ε) := by
  have hn' := List.pairwise_map.mp hn
  have h := Fusion.compiles_chain ha hb pl γ ε mmax hmax hn'
  rw [rawChain_eq] at h
  have h' := compiles_shearX ha hb ((totalCorrection (pl.map Fast.PlannedPass.spec) γ base).scale ε)
  have hc := compiles_seq h h'
  simpa [scanner,fusedScannerCost,Fusion.chainCost,List.map_map,Function.comp_def,
    totalCorrection_length _ _ _ hs] using hc

end CW2.Batch
