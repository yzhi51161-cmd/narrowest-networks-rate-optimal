import CW2.MarkerFusionCore
import CW2.TableBudget

noncomputable section
namespace CW2

def specOf (s : ℕ) (p : CellPass) : ScanSpec :=
  ⟨p.blocks,p.scale,p.offset,p.amp,
    (fun j => (3/2)/(8:ℝ)^(s+p.start+j)),p.sign,
    List.replicate (p.wordLength s) (Readout.fixed false)⟩

def tableCodes (s : ℕ) (ps : List CellPass) (i : ℕ) :=
  Readout.code s i (Table.wordData ps i)

theorem tableCodes_strict (s : ℕ) (ps : List CellPass) (i j : ℕ)
    (hij : i < j) (hj : j < 2^s) : tableCodes s ps i < tableCodes s ps j :=
  Readout.code_strict s i j hij hj _ _

theorem specOf_cost (s : ℕ) (p : CellPass) : CW2.Fusion.passCost (specOf s p)=p.cost s := by
  simp [specOf,Fusion.passCost,CellPass.cost]

theorem table_scanner_cost (s : ℕ) (ps : List CellPass) :
    ((ps.map (specOf s)).map Fusion.passCost).sum=Table.ledger s ps := by
  simp [Table.ledger,List.map_map,Function.comp_def,specOf_cost]

theorem spec_valid {h : ℝ} (R s : ℕ) (rows : ℕ→ℕ→ℝ)
    {p : CellPass} (hp : p∈Table.build h R 0 rows) :
    (specOf s p).Valid (2^s) (4*(2:ℝ)^R) (tableCodes s (Table.build h R 0 rows)) := by
  obtain ⟨hm,ha,ho,ho',hspan⟩ := Table.build_geometry h R 0 rows hp
  have hspan' : edge p.scale p.blocks=4*(2:ℝ)^R := by
    simp only [Nat.add_zero] at hspan
    unfold edge
    linear_combination 4*hspan
  have hread : ∀ i : ℕ, ∀ j < p.blocks,
    Readout.regular (specOf s p).word (tableCodes s (Table.build h R 0 rows) i+(specOf s p).marks j) ∧
    Readout.slope (specOf s p).word (tableCodes s (Table.build h R 0 rows) i+(specOf s p).marks j)=(specOf s p).signs i j := by
    intro i j hj
    obtain ⟨before,after,hlen,hdata⟩ := Table.build_word_split h R 0 rows i hp hj
    have hK : s+before.length+2 ≤ p.wordLength s := by
      simp [CellPass.wordLength]; omega
    have h := Readout.common_word_reads s i (p.wordLength s) before after (!(p.bits i j)) hK
    dsimp only at h
    rw [←hdata,hlen] at h
    have hsign : -Readout.sign (Readout.fixed (!(p.bits i j)))=p.sign i j := by
      cases hb : p.bits i j <;> simp [Readout.sign,Readout.fixed,CellPass.sign,hb]
    rw [hsign] at h
    simpa [specOf,tableCodes,Nat.add_assoc] using h
  exact ⟨hm,ha,ho,ho',hspan',fun i hi j hj => (hread i j hj).1,
    fun i hi j hj => (hread i j hj).2,fun i hi j hj => by
      dsimp [specOf,CellPass.sign]; split_ifs <;> simp⟩

theorem table_valid {h : ℝ} (R s : ℕ) (rows : ℕ→ℕ→ℝ) :
    ∀ t∈(Table.build h R 0 rows).map (specOf s),
      t.Valid (2^s) (4*(2:ℝ)^R) (tableCodes s (Table.build h R 0 rows)) := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  exact spec_valid R s rows hp

end CW2
