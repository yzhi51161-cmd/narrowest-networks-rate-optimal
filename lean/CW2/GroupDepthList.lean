import CW2.GroupDepth

namespace CW2.GroupDepth
open CW2.Depth

def mass (ps : List (ℕ × ℕ)) : ℕ := (ps.map Prod.fst).sum

def passBase (s : ℕ) (p : ℕ × ℕ) : ℕ :=
  4*(s+1)+4*(p.1-1)+min (6*p.1) (2*p.2+6)

def reverseCharge (s c : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p::ps => passBase s p + 4*p.1*(c+1) + reverseCharge s (c+1) ps

theorem scan_snoc (s pre : ℕ) (ps : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    groupScan s pre (ps++[p]) =
      groupScan s pre ps+passBase s p+4*(pre+mass ps+p.1) := by
  induction ps generalizing pre with
  | nil => simp [groupScan,passBase,mass]; ring
  | cons h t ih =>
    simp only [List.cons_append,groupScan,mass,List.map_cons,List.sum_cons]
    rw [ih]
    unfold mass
    ring

theorem reverseCharge_add (s c d : ℕ) (ps : List (ℕ × ℕ)) :
    reverseCharge s (c+d) ps = reverseCharge s c ps+4*d*mass ps := by
  induction ps generalizing c with
  | nil => simp [reverseCharge,mass]
  | cons h t ih =>
    simp only [reverseCharge,mass,List.map_cons,List.sum_cons]
    rw [show c+d+1=c+1+d by omega,ih]
    unfold mass
    ring

theorem scan_reverse (s : ℕ) (ps : List (ℕ × ℕ)) :
    groupScan s 0 ps.reverse=reverseCharge s 0 ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.reverse_cons,scan_snoc,ih]
    have hm : mass ps.reverse=mass ps := by simp [mass,List.map_reverse,List.sum_reverse_nat]
    rw [hm]
    simp only [reverseCharge,Nat.zero_add]
    have hr := reverseCharge_add s 0 1 ps
    norm_num at hr
    rw [hr]
    ring

def selected (g i : ℕ) (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((ps.zipIdx i).filter fun p => p.2%7=g).map Prod.fst

def selectedCharge (s g i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p::ps => (if i%7=g then passBase s p+4*p.1*(i/7+1) else 0) +
      selectedCharge s g (i+1) ps

def flatCharge (s i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p::ps => passBase s p+4*p.1*(i/7+1)+flatCharge s (i+1) ps

theorem selected_cons (g i : ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    selected g i (p::ps) =
      if i%7=g then p::selected g (i+1) ps else selected g (i+1) ps := by
  by_cases h : i%7=g <;> simp [selected,h]

theorem selectedCount_step (g i : ℕ) (hg : g<7) :
    (i+1+6-g)/7 = (i+6-g)/7 + if i%7=g then 1 else 0 := by
  split_ifs <;> omega

theorem selectedCount_here (g i : ℕ) (hg : g<7) (h : i%7=g) :
    (i+6-g)/7 = i/7 := by omega

theorem selectedCharge_spec (s g i : ℕ) (hg : g<7) (ps : List (ℕ × ℕ)) :
    reverseCharge s ((i+6-g)/7) (selected g i ps)=selectedCharge s g i ps := by
  induction ps generalizing i with
  | nil => simp [selected,reverseCharge,selectedCharge]
  | cons p ps ih =>
    rw [selected_cons]
    by_cases h : i%7=g
    · have hc := selectedCount_step g i hg
      simp only [h,if_true] at hc
      simp only [h,if_true,reverseCharge,selectedCharge]
      rw [←hc,ih,hc,selectedCount_here g i hg h]
    · have hc := selectedCount_step g i hg
      simp only [h,if_false,Nat.add_zero] at hc
      simp only [h,if_false,selectedCharge,Nat.zero_add]
      rw [←hc,ih]

theorem groupScan_selected (s R g : ℕ) (hg : g<7) :
    groupScan s 0 (groupWeights R g)=selectedCharge s g 0 (weights R) := by
  change groupScan s 0 (selected g 0 (weights R)).reverse=_
  rw [scan_reverse]
  have h := selectedCharge_spec s g 0 hg (weights R)
  have hc : ((0+6-g)/7)=0 := by omega
  simpa [hc] using h

private theorem sum_map_add_nat {A : Type} (xs : List A) (f g : A→ℕ) :
    (xs.map (fun x => f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_selectedCharge (s i : ℕ) (ps : List (ℕ × ℕ)) :
    ((List.range 7).map fun g => selectedCharge s g i ps).sum=flatCharge s i ps := by
  induction ps generalizing i with
  | nil => simp [selectedCharge,flatCharge,List.range_succ]
  | cons p ps ih =>
    simp only [selectedCharge,flatCharge]
    rw [sum_map_add_nat,ih]
    have h : i%7<7 := Nat.mod_lt _ (by decide)
    have hh : i%7=0 ∨ i%7=1 ∨ i%7=2 ∨ i%7=3 ∨ i%7=4 ∨ i%7=5 ∨ i%7=6 := by omega
    rcases hh with hh | hh | hh | hh | hh | hh | hh <;> simp [hh,List.range_succ]

theorem flatCharge_append (s i : ℕ) (ps qs : List (ℕ × ℕ)) :
    flatCharge s i (ps++qs)=flatCharge s i ps+flatCharge s (i+ps.length) qs := by
  induction ps generalizing i with
  | nil => simp [flatCharge]
  | cons p ps ih =>
    simp only [List.cons_append,flatCharge,List.length_cons,ih]
    rw [show i+ (ps.length+1) = i+1+ps.length by omega]
    omega

theorem flatCharge_replicate (s i a m k : ℕ) (hm : 1≤m) :
    flatCharge s i (List.replicate a (m,k)) =
      a*(4*s+4*m+min (6*m) (2*k+6)) + 4*m*(floorSum (i+a)-floorSum i) := by
  induction a generalizing i with
  | zero => simp [flatCharge]
  | succ a ih =>
    rw [List.replicate_succ,flatCharge,ih]
    have h₁ := floorSum_mono (show i≤i+1 by omega)
    have h₂ := floorSum_mono (show i+1≤i+1+a by omega)
    have h₃ : floorSum (i+1+a)-floorSum (i+1)+(i/7+1) =
      floorSum (i+a+1)-floorSum i := by
      rw [show i+a+1=i+1+a by omega]
      have h : floorSum (i+1)=floorSum i+(i/7+1) := rfl
      omega
    unfold passBase
    simp only [Prod.fst,Prod.snd]
    have hb : 4*(s+1)+4*(m-1)=4*s+4*m := by omega
    rw [show 4*(s+1)+4*(m-1)+min (6*m) (2*k+6) =
      4*s+4*m+min (6*m) (2*k+6) by rw [hb]]
    have he : 4*m*(floorSum (i+1+a)-floorSum (i+1)+(i/7+1)) =
      4*m*(floorSum (i+a+1)-floorSum i) := by rw [h₃]
    rw [Nat.mul_add] at he
    rw [show i+(a+1)=i+a+1 by omega]
    have ht : (a+1)*(4*s+4*m+min (6*m) (2*k+6)) =
        a*(4*s+4*m+min (6*m) (2*k+6))+(4*s+4*m+min (6*m) (2*k+6)) := by ring
    rw [ht]
    omega

def weightsFrom : ℕ → ℕ → List (ℕ × ℕ)
  | r,0 => List.replicate (planes r) (1,0)
  | r,k+1 => List.replicate (planes r) (2^(k+1),k+1) ++ weightsFrom (r+1) k

theorem weightsFrom_range (r k : ℕ) :
    weightsFrom r k = (List.range' r (k+1)).flatMap
      (fun t => List.replicate (planes t) (2^(r+k-t),r+k-t)) := by
  induction k generalizing r with
  | zero => simp [weightsFrom,List.range'_succ]
  | succ k ih =>
    rw [weightsFrom,List.range'_succ,List.flatMap_cons,ih]
    simp only [show r+(k+1)-r=k+1 by omega]
    rw [show r+1+k=r+(k+1) by omega]

theorem weights_eq (R : ℕ) : weights R=weightsFrom 0 R := by
  rw [weightsFrom_range,weights,List.range_eq_range']
  simp

theorem flatCharge_weightsFrom (s r k i : ℕ) :
    flatCharge s i (weightsFrom r k) =
      4*weightedFloor r k i+4*prefixSize r k+otherCost s r k := by
  induction k generalizing r i with
  | zero =>
    simp only [weightsFrom]
    rw [flatCharge_replicate s i (planes r) 1 0 (by decide)]
    simp [weightedFloor,prefixSize,otherCost] <;> ring
  | succ k ih =>
    rw [weightsFrom,flatCharge_append,List.length_replicate,
      flatCharge_replicate s i (planes r) (2^(k+1)) (k+1) (by exact Nat.pow_pos (by decide : (0:ℕ) < 2)),ih]
    rw [weightedFloor,prefixSize,otherCost]
    ring

theorem groupActual_eq (s R : ℕ) : groupActual s R=groupBudget s R := by
  unfold groupActual groupBudget
  have hmap : (List.range 7).map (fun g => groupScan s 0 (groupWeights R g)) =
      (List.range 7).map (fun g => selectedCharge s g 0 (weights R)) := by
    apply List.map_congr_left
    intro g hg
    exact groupScan_selected s R g (List.mem_range.mp hg)
  rw [hmap,sum_selectedCharge,weights_eq,flatCharge_weightsFrom]

theorem groupActual_le (s R : ℕ) (hs : s≤R+6) : groupActual s R≤764*2^R := by
  rw [groupActual_eq]
  exact groupBudget_le s R hs

end CW2.GroupDepth
