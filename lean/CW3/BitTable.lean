import CW3.DecodeMath

noncomputable section
namespace CW3.DM

inductive Triple where
  | mk (a b c : Bool)

def packet (v : ℝ) : List BitOp := [⟨v,-1⟩,⟨v,3⟩,⟨v,1⟩]
def emit (v : ℝ) : Triple → List Event
  | .mk a b c => [(a,⟨v,-1⟩),(b,⟨v,3⟩),(c,⟨v,1⟩)]

def isig (b : Bool) : ℤ := if b then -1 else 1
def ii (b : Bool) : ℤ := if b then 1 else 0
def letter : Triple → ℤ
  | .mk a b c => ii c + isig c*(3*ii b) + isig c*isig b*(-ii a)

theorem letter_surject {k : ℤ} (hl : -3 ≤ k) (hr : k ≤ 3) : ∃ t, letter t=k := by
  interval_cases k <;>
    first
    | exact ⟨.mk false false false,rfl⟩
    | exact ⟨.mk false false true,rfl⟩
    | exact ⟨.mk false true false,rfl⟩
    | exact ⟨.mk false true true,rfl⟩
    | exact ⟨.mk true false false,rfl⟩
    | exact ⟨.mk true false true,rfl⟩
    | exact ⟨.mk true true false,rfl⟩
    | exact ⟨.mk true true true,rfl⟩

@[simp] theorem emit_ops (v : ℝ) (t : Triple) : (emit v t).map Prod.snd = packet v := by
  cases t; rfl

theorem signal_emit (t : Triple) (v p c : ℝ) (l : List Event) :
    signal p c (emit v t ++ l) =
      orient (l.map Prod.fst)*(letter t:ℝ)*c*hat v p + signal p c l := by
  cases t with
  | mk a b d =>
    cases a <;> cases b <;> cases d <;>
      simp [signal,emit,letter,orient,ind,sign,isig,ii] <;> ring

/-- Compile arbitrary finite ternary-signed curvature digits into a common sequence of
three bit weights per letter. Both the word and its suffix orientations are chosen
independently of the continuous phase, the correction scale, and the row payload. -/
theorem code_row (row : List (ℝ × ℤ)) (hb : ∀ u ∈ row, -3 ≤ u.2 ∧ u.2 ≤ 3) :
    ∃ w : List Event, w.map Prod.snd = row.flatMap (fun u => packet u.1) ∧
      ∀ p c, signal p c w = c*(row.map (fun u => (u.2:ℝ)*hat u.1 p)).sum := by
  induction row with
  | nil => exact ⟨[],rfl,by simp [signal]⟩
  | cons x xs ih =>
    obtain ⟨l,hL,hS⟩ := ih (fun u hu => hb u (by simp [hu]))
    obtain ⟨lo,hi⟩ := hb x (by simp)
    have hh : orient (l.map Prod.fst)=1 ∨ orient (l.map Prod.fst) = -1 := by
      exact (abs_eq (by norm_num)).mp (orient_abs _)
    have hge : ∃ t, orient (l.map Prod.fst)*(letter t:ℝ) = (x.2:ℝ) := by
      rcases hh with h|h
      · obtain ⟨t,ht⟩ := letter_surject lo hi
        exact ⟨t,by rw [h,ht,one_mul]⟩
      · obtain ⟨t,ht⟩ := letter_surject (k := -x.2) (by omega) (by omega)
        exact ⟨t,by rw [h,ht]; push_cast; ring⟩
    obtain ⟨t,ht⟩ := hge
    refine ⟨emit x.1 t ++ l,by simp [hL],?_⟩
    intro p c; rw [signal_emit,ht,hS]; simp; ring

def locations (m : ℕ) : List ℝ := (List.range (m-1)).map (fun i : ℕ => ((i:ℝ)+1)/m)
def rowOps (m : ℕ) : List BitOp := (locations m).flatMap packet

theorem packet_length (l : List ℝ) : (l.flatMap packet).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [packet,ih]; omega

theorem rowOps_length (m : ℕ) : (rowOps m).length=3*(m-1) := by
  rw [rowOps,packet_length]; simp only [locations,List.length_map,List.length_range]

theorem locations_valid {m : ℕ} (hm : 1 ≤ m) (v : ℝ) (hv : v ∈ locations m) :
    v ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have hi' := List.mem_range.mp hi
  have hR : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨by positivity,(div_le_one hR).mpr ?_⟩
  exact_mod_cast (by omega : i+1 ≤ m)

theorem rowOps_valid {m : ℕ} (hm : 1 ≤ m) (q : BitOp) (hq : q ∈ rowOps m) :
    q.v ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hq
  have h := locations_valid hm v hv
  simp [packet] at hq
  rcases hq with rfl|rfl|rfl <;> exact h

theorem budget_eq (w : List Event) (c : ℝ) :
    budget c w = |c|/4 * ((w.map Prod.snd).map (fun q => |q.κ|)).sum := by
  induction w with
  | nil => simp [budget]
  | cons s l ih => rcases s with ⟨b,q⟩; simp only [budget,ih,List.map_cons,List.sum_cons]; ring

theorem packet_mass (l : List ℝ) :
    ((l.flatMap packet).map (fun q => |q.κ|)).sum = 5*l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    change |(-1:ℝ)| + (|3| + (|1| + ((l.flatMap packet).map (fun q => |q.κ|)).sum)) = 5*((l.length+1:ℕ):ℝ)
    rw [ih]; push_cast; norm_num; ring

theorem budget_row {m : ℕ} {w : List Event} (hw : w.map Prod.snd=rowOps m) (c : ℝ) :
    budget c w = |c|/4 * (5*(m-1:ℕ)) := by
  rw [budget_eq,hw,rowOps,packet_mass]; simp [locations]

theorem pack_affine (bs : List Bool) (Y : ℝ) :
    pack bs Y = pack bs 0 + (orient bs/(6*2^bs.length))*Y := by
  rw [← zero_add Y,pack_add]; ring


private theorem range_real_sum (F : ℕ → ℝ) (k : ℕ) :
    ((List.range k).map F).sum = ∑ i ∈ Finset.range k, F i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

/-- Packet-selection theorem in the same order as the physical three-bit sweep. -/
theorem choose_controls (m : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i < m-1, -3 ≤ a i ∧ a i ≤ 3) :
    ∃ w : List Event, w.map Prod.snd = rowOps m ∧ ∀ p c,
      signal p c w = -c*∑ i ∈ Finset.range (m-1),
        (a i:ℝ)*hat (((i:ℝ)+1)/m) p := by
  let row := (List.range (m-1)).map (fun i : ℕ => ((((i:ℝ)+1)/m),-(a i)))
  have hb : ∀ x ∈ row, -3 ≤ x.2 ∧ x.2 ≤ 3 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨h0,h1⟩ := ha i (List.mem_range.mp hi)
    dsimp; omega
  obtain ⟨w,hO,hW⟩ := code_row row hb
  refine ⟨w,?_,?_⟩
  · simpa only [rowOps,locations,row,List.flatMap_map,Function.comp_def] using hO
  · intro p c; rw [hW]
    simp only [row,List.map_map,Function.comp_def,Int.cast_neg,neg_mul,range_real_sum,
      Finset.sum_neg_distrib,mul_neg,neg_mul]

end CW3.DM
