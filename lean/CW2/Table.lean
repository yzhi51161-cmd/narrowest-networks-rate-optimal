import CW2.Wavelet
import CW2.Depth

noncomputable section
namespace CW2

structure CellPass where
  blocks : ℕ
  scale : ℝ
  offset : ℝ
  amp : ℝ
  bits : ℕ → ℕ → Bool
  start : ℕ

def CellPass.wordLength (p : CellPass) (s : ℕ) := s + p.start + p.blocks + 1
def CellPass.sign (p : CellPass) (i j : ℕ) : ℝ := if p.bits i j then 1 else -1
def CellPass.cost (p : CellPass) (s : ℕ) := 4*p.wordLength s + 10*p.blocks

namespace Table
open Dyadic

/-- The direction of travel is positive on even rows. -/
def forward (i : ℕ) : Bool := decide (i%2=0)
def direction (i : ℕ) : ℝ := if forward i then 1 else -1

def digit (i : ℕ) (c : ℝ) : Bool := if forward i then decide (0≤c) else !(decide (0≤c))

theorem digit_sign (i : ℕ) (c : ℝ) :
    (if digit i c then (1:ℝ) else -1) = direction i * polarity c := by
  unfold digit direction polarity
  by_cases hi : forward i = true <;> by_cases hc : 0 ≤ c <;> simp [hi,hc]

def pass (h : ℝ) (r m j : ℕ) (rows : ℕ → ℕ → ℝ) (right : Bool) : CellPass :=
  let a := (2:ℝ)^r
  {blocks := m, scale := a, offset := if right then 5*a/2 else 3*a/2,
   amp := radius h r / 2^(j+1),
   bits := fun i k => digit i (residue (radius h r) ((if right then cR else cL) (rows i) k) j),
   start := 0}

def level (h : ℝ) (r m : ℕ) (rows : ℕ→ℕ→ℝ) : ℕ → List CellPass
  | 0 => []
  | j+1 => level h r m rows j ++ [pass h r m j rows false,pass h r m j rows true]

def raw (h : ℝ) : ℕ → ℕ → (ℕ→ℕ→ℝ) → List CellPass
  | 0,r,rows => level h r 1 rows (nbits r)
  | R+1,r,rows => raw h R (r+1) (fun i => coarsen (rows i)) ++
      level h r (2^(R+1)) rows (nbits r)

def mass (l : List CellPass) := (l.map CellPass.blocks).sum

@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_cons (p : CellPass) (l : List CellPass) : mass (p::l) = p.blocks+mass l := rfl
@[simp] theorem mass_append (l t : List CellPass) : mass (l++t)=mass l+mass t := by
  simp [mass,List.sum_append]

def indexFrom : ℕ → List CellPass → List CellPass
  | _,[] => []
  | n,p::ps => {p with start := n} :: indexFrom (n+p.blocks) ps

def build (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) := indexFrom 0 (raw h R r rows)

theorem indexFrom_append (n : ℕ) (l t : List CellPass) :
    indexFrom n (l++t) = indexFrom n l ++ indexFrom (n+mass l) t := by
  induction l generalizing n with
  | nil => simp [indexFrom]
  | cons p l ih => simp [indexFrom,ih,Nat.add_assoc]

@[simp] theorem level_mass (h : ℝ) (r m j : ℕ) (rows : ℕ→ℕ→ℝ) :
    mass (level h r m rows j) = 2*j*m := by
  induction j with
  | zero => simp [level]
  | succ j ih => simp [level,ih,pass]; ring

@[simp] theorem mass_raw (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) :
    mass (raw h R r rows) = Depth.prefixSize r R := by
  induction R generalizing r rows with
  | zero => simp [raw,Depth.prefixSize,Depth.planes,nbits] <;> ring
  | succ R ih => simp [raw,ih,Depth.prefixSize,Depth.planes,nbits] <;> ring

/-- Store the negative of the desired sign, since the reader returns the negative digit. -/
def negBits (p : CellPass) (i : ℕ) := (List.range p.blocks).map (fun j => !(p.bits i j))
def wordData (l : List CellPass) (i : ℕ) := l.flatMap (fun p => negBits p i)

@[simp] theorem length_negBits (p : CellPass) (i : ℕ) : (negBits p i).length = p.blocks := by
  simp [negBits]

@[simp] theorem data_length (l : List CellPass) (i : ℕ) : (wordData l i).length = mass l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [wordData,List.flatMap_cons] at ih ⊢; exact ih

@[simp] theorem data_index (n : ℕ) (l : List CellPass) (i : ℕ) :
    wordData (indexFrom n l) i = wordData l i := by
  induction l generalizing n with
  | nil => rfl
  | cons p l ih =>
    change negBits p i ++ wordData (indexFrom (n+p.blocks) l) i = negBits p i ++ wordData l i
    rw [ih]

/-- Every stored bit has the advertised zero-based address, including first/last columns. -/
theorem word_split (n : ℕ) (l : List CellPass) (i : ℕ) {p : CellPass}
    (hp : p ∈ indexFrom n l) {j : ℕ} (hj : j<p.blocks) :
    ∃ before after : List Bool, (n+before.length = p.start+j) ∧
        wordData l i = before++(!(p.bits i j))::after := by
  induction l generalizing n with
  | nil => simp [indexFrom] at hp
  | cons q l ih =>
    change p∈{q with start:=n}::indexFrom (n+q.blocks) l at hp
    rcases List.mem_cons.mp hp with hp | hp
    · subst p
      change j<q.blocks at hj
      let ds := negBits q i
      have hj' : j<ds.length := by simpa [ds] using hj
      have hget : ds[j] = !(q.bits i j) := by simp [ds,negBits]
      have hsplit : ds = ds.take j ++ ds[j] :: ds.drop (j+1) :=
        by rw [List.getElem_cons_drop hj', List.take_append_drop]
      refine ⟨ds.take j,ds.drop (j+1) ++ wordData l i,?_,?_⟩
      · simp [List.length_take,Nat.min_eq_left (Nat.le_of_lt hj')]
      · change ds++wordData l i = _
        conv_lhs => lhs; rw [hsplit]
        simp [hget,List.append_assoc]
    · obtain ⟨b,a,hb,hh⟩ := ih (n+q.blocks) hp
      refine ⟨negBits q i++b,a,?_,?_⟩
      · simp only [List.length_append,length_negBits]; omega
      · change negBits q i ++ wordData l i = _
        rw [hh,List.append_assoc]

theorem build_word_split (h : ℝ) (R r : ℕ) (rows : ℕ→ℕ→ℝ) (i : ℕ)
    {p : CellPass} (hp : p ∈ build h R r rows) {j : ℕ} (hj : j<p.blocks) :
    ∃ before after : List Bool, before.length=p.start+j ∧
        wordData (build h R r rows) i = before++(!(p.bits i j))::after := by
  simpa [build] using word_split 0 (raw h R r rows) i hp hj

end Table
end CW2
