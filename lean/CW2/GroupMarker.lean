import CW2.GroupPass
import CW2.PeriodicComb
import CW2.MarkerFusionCore

noncomputable section
namespace CW2.Grouped
open Fusion

def rawChain (α γ ε : ℝ) : List Fast.PlannedPass→Point→Point
  | [] => id
  | t::ps => rawChain α γ ε ps ∘ rawPass t α γ ε

def groupPassCost (t : ScanSpec) : ℕ :=
  4*t.word.length+4*(t.blocks-1)+min (6*t.blocks) (2*t.blocks.log2+6)

def chainCost (pl : List Fast.PlannedPass) : ℕ :=
  (pl.map fun t => groupPassCost t.spec).sum

/-- Local exact realizability on closed balls already implies continuity. -/
theorem continuous_exact {α : ℝ} {d : ℕ} {f : Point→Point}
    (h : Compiles α d f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨N,_,he⟩ := h (Metric.closedBall x 1) (isCompact_closedBall x 1)
  apply ((N.continuous_eval α).continuousAt).congr_of_eventuallyEq
  filter_upwards [Metric.closedBall_mem_nhds x (zero_lt_one : (0:ℝ) <1)] with z hz
  exact (he hz).symm

private theorem ofExact {α : ℝ} {d : ℕ} {f : Point→Point}
    (h : Compiles α d f) : ApproxCompiles α d f := approxCompiles_of_compiles h (continuous_exact h)

/-- Four linear folded scans; only the middle shear is periodic-approximate. -/
theorem depositApprox {α : ℝ} (ha : 0 < α) (hb : α <1) (t : Fast.PlannedPass) (γ ε : ℝ)
    (hg : 0 < γ) (hgs : γ < t.spec.scale) (ho : 3*t.spec.scale/2 ≤ t.spec.offset)
    (ho' : t.spec.offset ≤ 5*t.spec.scale/2) (hpow : t.spec.blocks=2^t.spec.blocks.log2) :
    ApproxCompiles α (4*t.spec.word.length+min (6*t.spec.blocks) (2*t.spec.blocks.log2+6))
      (FastReadout.deposition α t.θ (t.spec.scale/2) ε t.spec.word (hat t.spec γ).run) := by
  let ds := t.spec.word
  let a := t.spec.scale
  let k := t.spec.blocks.log2
  have hshift (v : ℝ) : ApproxCompiles α (2*ds.length) (FastReadout.shift α t.θ v ds) := by
    apply ofExact
    rw [FastReadout.shift_eq]
    simpa only [List.length_map] using compiles_fastReader ha hb (t.θ*(1-α)) (ds.map Readout.Digit.base)
      (FastReadout.travel α t.θ v ds 1)
  have hmid := approxCompiles_altTeeth_scale ha hb (lt_trans hg hgs) (sub_pos.mpr hgs)
    (by linarith : t.spec.scale-γ ≤ t.spec.offset) (by linarith : t.spec.offset+(t.spec.scale-γ) ≤ 4*t.spec.scale)
    k (ε*(2*t.spec.amp))
  have hp : t.spec.blocks=2^k := hpow
  rw [←hp] at hmid
  have he : FastReadout.comb ε (hat t.spec γ).run =
      shearX ((altTeeth a t.spec.offset (a-γ) t.spec.blocks).scale (ε*(2*t.spec.amp))).run := by
    funext z; dsimp only [FastReadout.comb,hat,shearX,a]
    simp only [HingeSum.run_scale]; congr 1 <;> ring
  rw [←he] at hmid
  have h := approxCompiles_seq (approxCompiles_seq (hshift (a/2)) hmid) (hshift (-(a/2)))
  convert h using 1 <;> dsimp only [k,ds] <;> omega

private theorem merge_shear (g h : HingeSum) :
    shearX h.run ∘ shearX (g.scale (-1)).run =
      shearX (h.merge (g.scale (-1))).run := by
  funext z; rcases z with ⟨x,y⟩; apply Prod.ext
  · simp [shearX,Function.comp_def,HingeSum.run_scale]; ring
  · rfl

private theorem removeMark_eq (g : HingeSum) :
    removeMark g.run = shearX (g.scale (-1)).run := by
  funext z; simp [removeMark,shearX,HingeSum.run_scale,sub_eq_add_neg]

private theorem attached {α : ℝ} (ha : 0 < α) (hb : α <1)
    (pl : List Fast.PlannedPass) (prev : HingeSum) (γ ε : ℝ) (maxM : ℕ)
    (hprev : prev.knots.length ≤ 2*(maxM-1))
    (hmax : ∀ t∈pl, t.spec.blocks ≤ maxM)
    (hdep : ∀ t∈pl, ApproxCompiles α (4*t.spec.word.length+
       min (6*t.spec.blocks) (2*t.spec.blocks.log2+6))
       (FastReadout.deposition α t.θ (t.spec.scale/2) ε t.spec.word (hat t.spec γ).run))
    (hp : ∀ t∈pl, Subknots prev (t.spec.marker γ))
    (hn : List.Pairwise (fun t u : Fast.PlannedPass => PassNested γ t.spec u.spec) pl) :
    ApproxCompiles α (chainCost pl+4*(maxM-1)) (rawChain α γ ε pl ∘ shearX (prev.scale (-1)).run) := by
  induction pl generalizing prev with
  | nil =>
    have hc := ofExact (compiles_shearX ha hb (prev.scale (-1)))
    apply approxCompiles_mono (by simpa [rawChain,Function.comp_def] using hc)
    simp [chainCost]; omega
  | cons t pl ih =>
    let m := t.spec.marker γ
    let D := FastReadout.deposition α t.θ (t.spec.scale/2) ε t.spec.word (hat t.spec γ).run
    have hsub : ∀ x∈(prev.scale (-1)).knots.map Prod.fst, x∈m.knots.map Prod.fst := by
      rw [scale_positions]; exact hp t List.mem_cons_self
    let joint := m.merge (prev.scale (-1))
    have hc1 := ofExact (compiles_shearX ha hb joint)
    have hc2 := hdep t List.mem_cons_self
    have hm : m.knots.length=2*(t.spec.blocks-1) := by simp [m,ScanSpec.marker]
    have hnest := List.pairwise_cons.mp hn
    have hc3 := ih m (by rw [hm]; have h := hmax t List.mem_cons_self; omega)
      (fun u hu => hmax u (List.mem_cons_of_mem _ hu))
      (fun u hu => hdep u (List.mem_cons_of_mem _ hu))
      (fun u hu => hnest.1 u hu) hnest.2
    have he : rawChain α γ ε (t::pl) ∘ shearX (prev.scale (-1)).run =
        (rawChain α γ ε pl ∘ shearX (m.scale (-1)).run) ∘ (D ∘ shearX joint.run) := by
      change (rawChain α γ ε pl ∘ marked m.run D) ∘ shearX (prev.scale (-1)).run = _
      unfold marked
      rw [removeMark_eq m]
      simp only [Function.comp_assoc,show shearX m.run ∘ shearX (prev.scale (-1)).run =
        shearX joint.run from merge_shear prev m]
    rw [he]
    have hc := approxCompiles_seq (approxCompiles_seq hc1 hc2) hc3
    apply approxCompiles_mono hc
    have hlen : joint.knots.length=m.knots.length := HingeSum.merge_length hsub
    simp only [chainCost,List.map_cons,List.sum_cons,groupPassCost]
    omega

theorem approx_chain {α : ℝ} (ha : 0 < α) (hb : α <1) (pl : List Fast.PlannedPass)
    (γ ε : ℝ) (maxM : ℕ) (hmax : ∀t∈pl,t.spec.blocks ≤ maxM)
    (hdep : ∀ t∈pl, ApproxCompiles α (4*t.spec.word.length+min (6*t.spec.blocks) (2*t.spec.blocks.log2+6))
       (FastReadout.deposition α t.θ (t.spec.scale/2) ε t.spec.word (hat t.spec γ).run))
    (hn : List.Pairwise (fun t u : Fast.PlannedPass => PassNested γ t.spec u.spec) pl) :
    ApproxCompiles α (chainCost pl+4*(maxM-1)) (rawChain α γ ε pl) := by
  let z : HingeSum := ⟨0,0,[]⟩
  have hi : shearX (z.scale (-1)).run=id := by
    funext x; simp [z,shearX,HingeSum.run,hingeTerms,HingeSum.scale]
  have hc := attached ha hb pl z γ ε maxM (by simp [z]) hmax hdep (by simp [Subknots,z]) hn
  simpa [hi,Function.comp_id] using hc

end CW2.Grouped
