import CW2.BatchPlan
import CW2.TableScan

noncomputable section
namespace CW2.Batch

@[simp] theorem translate_positions (g : HingeSum) (t : ℝ) :
    (g.translate t).knots.map Prod.fst = (g.knots.map Prod.fst).map (fun x => x-t) := by
  simp [HingeSum.translate,List.map_map,Function.comp_def]

@[simp] theorem mean_scale_positions (g : HingeSum) (a t : ℝ) :
    (meanCorrection (g.scale a) t).knots.map Prod.fst = (meanCorrection g t).knots.map Prod.fst := by
  simp [meanCorrection,HingeSum.plus]

def templateLevel (r m : ℕ) (γ : ℝ) : HingeSum :=
  let a : ℝ := 2^r
  (meanCorrection (teeth a (3*a/2) (a-γ) m) (a/2)).plus
    (meanCorrection (teeth a (5*a/2) (a-γ) m) (a/2))

def template (γ : ℝ) : ℕ → ℕ → HingeSum
  | 0,r => templateLevel r 1 γ
  | R+1,r => (template γ R (r+1)).plus (templateLevel r (2^(R+1)) γ)

@[simp] theorem templateLevel_length (r m : ℕ) (γ : ℝ) :
    (templateLevel r m γ).knots.length=12*m := by
  simp [templateLevel,meanCorrection_knots]; omega

theorem template_length (γ : ℝ) (R r : ℕ) :
    (template γ R r).knots.length≤24*2^R := by
  induction R generalizing r with
  | zero => simp [template]
  | succ R ih =>
    simp only [template,HingeSum.plus_length,templateLevel_length,pow_succ]
    have h := ih (r+1)
    omega

theorem level_static (h γ : ℝ) (r m j s : ℕ) (rows : ℕ→ℕ→ℝ) {p : CellPass}
    (hp : p∈Table.level h r m rows j) :
    ∀ x∈(correction (specOf s p) γ).knots.map Prod.fst,
      x∈(templateLevel r m γ).knots.map Prod.fst := by
  induction j with
  | zero => simp [Table.level] at hp
  | succ j ih =>
    simp only [Table.level,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hh|he|he
    · exact ih hh
    all_goals
      subst p
      intro x hx
      simp only [correction,ScanSpec.hat,specOf,Table.pass,mean_scale_positions,
        Bool.false_eq_true,if_false,if_true] at hx
      simp only [templateLevel,HingeSum.plus,List.map_append,List.mem_append]
    · exact Or.inl hx
    · exact Or.inr hx

theorem raw_static (h γ : ℝ) (R r s : ℕ) (rows : ℕ→ℕ→ℝ) {p : CellPass}
    (hp : p∈Table.raw h R r rows) :
    ∀ x∈(correction (specOf s p) γ).knots.map Prod.fst,
      x∈(template γ R r).knots.map Prod.fst := by
  induction R generalizing r rows with
  | zero => exact level_static h γ r 1 (Dyadic.nbits r) s rows hp
  | succ R ih =>
    rw [Table.raw,List.mem_append] at hp
    intro x hx
    rcases hp with hh|hh
    · have hey := ih (r+1) _ hh x hx
      simp only [template,HingeSum.plus,List.map_append,List.mem_append]
      exact Or.inl hey
    · have hey := level_static h γ r (2^(R+1)) (Dyadic.nbits r) s rows hh x hx
      simp only [template,HingeSum.plus,List.map_append,List.mem_append]
      exact Or.inr hey

theorem build_static (h γ : ℝ) (R r s : ℕ) (rows : ℕ→ℕ→ℝ) {p : CellPass}
    (hp : p∈Table.build h R r rows) :
    ∀ x∈(correction (specOf s p) γ).knots.map Prod.fst,
      x∈(template γ R r).knots.map Prod.fst := by
  obtain ⟨q,hq,he,_⟩ := Table.index_mem hp
  intro x hx
  apply raw_static h γ R r s rows hq
  have hh : correction (specOf s p) γ = correction (specOf s q) γ := by
    conv_lhs => rw [he]
    rfl
  rw [← hh]
  exact hx

end CW2.Batch
