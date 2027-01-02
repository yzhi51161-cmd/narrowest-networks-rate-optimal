import CW2.Program

noncomputable section
namespace CW2

/-- Only data, not assumptions: all claims about a machine step appear as
explicit hypotheses to the general composition lemma and must be proved for
the concrete list of instructions. -/
structure Write where
  machine : Point → Point
  value : ℝ
  cap : ℝ
  err : ℝ

def writeCap (l : List Write) : ℝ := (l.map Write.cap).sum
def writeError (l : List Write) : ℝ := (l.map Write.err).sum
def writeTotal (l : List Write) : ℝ := (l.map Write.value).sum
def writeRun (l : List Write) (z : Point) : Point := l.foldl (fun z e => e.machine z) z

/-- Uniformly compose exact horizontal writes with approximate normalized
values. The finite tube budget also covers the starting displacement. -/
theorem writeRun_row (q p ε : ℝ) (l : List Write) (M : ℝ)
    (h : ∀ e∈l, 0 ≤ e.cap ∧ 0 ≤ e.err ∧ ∀ v : ℝ,
      |v| ≤ M+writeCap l-e.cap →
      ∃ u : ℝ, |u| ≤ e.cap ∧ |u-e.value| ≤ e.err ∧
        e.machine (q+ε*v,p) = (q+ε*(v+u),p))
    (v : ℝ) (hv : |v|≤M) :
    ∃ u : ℝ, |u| ≤ writeCap l ∧ |u-writeTotal l| ≤ writeError l ∧
      writeRun l (q+ε*v,p) = (q+ε*(v+u),p) := by
  induction l generalizing M v with
  | nil => exact ⟨0,by simp [writeCap],by simp [writeTotal,writeError],by simp [writeRun]⟩
  | cons e l ih =>
    have he := h e (by simp)
    have htailcap : 0 ≤ writeCap l := by
      apply List.sum_nonneg
      intro a ha
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      exact (h z (List.mem_cons_of_mem e hz)).1
    obtain ⟨u,hu,hue,hou⟩ := he.2.2 v (by
      change |v| ≤ M+(e.cap+writeCap l)-e.cap
      linarith)
    have htail : ∀ z∈l, 0≤z.cap ∧ 0≤z.err ∧ ∀ w : ℝ,
        |w| ≤ M+e.cap+writeCap l-z.cap → ∃ t : ℝ, |t|≤z.cap ∧ |t-z.value|≤z.err ∧
            z.machine (q+ε*w,p)=(q+ε*(w+t),p) := by
      intro z hz
      obtain ⟨a,b,c⟩ := h z (List.mem_cons_of_mem e hz)
      refine ⟨a,b,fun w hw => c w ?_⟩
      change |w| ≤ M+(e.cap+writeCap l)-z.cap
      linarith
    obtain ⟨u',hu',hue',hrem⟩ := ih (M+e.cap) htail (v+u) ((abs_add_le _ _).trans (add_le_add hv hu))
    refine ⟨u+u',?_,?_,?_⟩
    · exact (abs_add_le _ _).trans (add_le_add hu hu')
    · change |u+u'-(e.value+writeTotal l)| ≤ e.err+writeError l
      rw [show u+u'-(e.value+writeTotal l)=(u-e.value)+(u'-writeTotal l) by ring]
      exact (abs_add_le _ _).trans (add_le_add hue hue')
    · change writeRun l (e.machine (q+ε*v,p))=_
      rw [hou,hrem]; simp only [add_assoc]

end CW2
