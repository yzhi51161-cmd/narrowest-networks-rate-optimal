import CW2.WideCodeSwitch
import CW2.TableScan

noncomputable section
namespace CW2.Grouped
open CW2.Readout

def specOf (B : ℝ) (hB : 8 ≤ B) (s : ℕ) (p : CellPass) : ScanSpec :=
  ⟨p.blocks,p.scale,p.offset,p.amp,
   (fun j => wideMark B hB s (p.start+j)),p.sign,
   wideWord B hB s (p.wordLength s)⟩

theorem wideWord_length (B : ℝ) (hB : 8 ≤ B) (s K : ℕ) (hK : s ≤ K) :
    (wideWord B hB s K).length=K := by
  simp [wideWord,Nat.add_sub_of_le hK]

theorem specOf_wordLength (B : ℝ) (hB : 8 ≤ B) (s : ℕ) (p : CellPass) :
    (specOf B hB s p).word.length=p.wordLength s := by
  unfold specOf
  apply wideWord_length
  simp [CellPass.wordLength]
  omega

theorem spec_read {B : ℝ} (hB : 8 ≤ B) (s : ℕ) (l : List CellPass) (i : ℕ)
    {p : CellPass} (hp : p∈Table.indexFrom 0 l) (j : ℕ) (hj : j < p.blocks) :
    Readout.regular (specOf B hB s p).word
      (wideCode B hB s i (Table.wordData (Table.indexFrom 0 l) i)+(specOf B hB s p).marks j) ∧
    Readout.slope (specOf B hB s p).word
      (wideCode B hB s i (Table.wordData (Table.indexFrom 0 l) i)+(specOf B hB s p).marks j) =
        (specOf B hB s p).signs i j := by
  obtain ⟨before,after,hl,hdata⟩ := Table.word_split 0 l i hp hj
  simp only [Nat.zero_add] at hl
  have hK : s+before.length+2 ≤ p.wordLength s := by simp only [CellPass.wordLength]; omega
  have h := wideWord_reads B hB s i (p.wordLength s) before after (!(p.bits i j)) hK
  dsimp only at h
  rw [←hdata,hl] at h
  have hsign : -Readout.sign (Readout.fixed (!(p.bits i j)))=p.sign i j := by
    cases hb : p.bits i j <;> simp [Readout.sign,Readout.fixed,CellPass.sign,hb]
  rw [hsign] at h
  simpa only [specOf,Table.data_index] using h

theorem valid_of_geometry {B : ℝ} (hB : 8 ≤ B) (s : ℕ) (l : List CellPass)
    (n : ℕ) (P : ℝ) {p : CellPass} (hp : p∈Table.indexFrom 0 l)
    (hm : 0 < p.blocks) (ha : 1 ≤ p.scale) (ho : 3*p.scale/2 ≤ p.offset)
    (ho' : p.offset ≤ 5*p.scale/2) (he : edge p.scale p.blocks=P) :
    (specOf B hB s p).Valid n P
      (fun i => wideCode B hB s i (Table.wordData (Table.indexFrom 0 l) i)) := by
  exact ⟨hm,ha,ho,ho',he,fun i _ j hj => (spec_read hB s l i hp j hj).1,
    fun i _ j hj => (spec_read hB s l i hp j hj).2,fun i _ j _ => by
      dsimp [specOf,CellPass.sign]; split_ifs <;> simp⟩

end CW2.Grouped
