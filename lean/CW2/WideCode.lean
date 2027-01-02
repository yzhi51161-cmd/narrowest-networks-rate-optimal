import CW2.Bank

noncomputable section
namespace CW2.Readout

def wideAddress (B : ℝ) (hB : 8≤B) : ℕ→ℕ→List Digit
  | 0,_ => []
  | s+1,i =>
    let b : Bool := !(decide (i<2^s))
    let d : Digit := if s=0 then ⟨b,B,hB⟩ else fixed b
    d :: wideAddress B hB s (if i<2^s then i else i-2^s)

@[simp] theorem wideAddress_length (B : ℝ) (hB : 8≤B) (s i : ℕ) :
    (wideAddress B hB s i).length=s := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih => simp only [wideAddress,List.length_cons,ih]

theorem wideAddress_bases (B : ℝ) (hB : 8≤B) (s i j : ℕ) :
    (wideAddress B hB s i).map Digit.base=(wideAddress B hB s j).map Digit.base := by
  induction s generalizing i j with
  | zero => rfl
  | succ s ih =>
    simp only [wideAddress,List.map_cons,List.cons.injEq]
    constructor
    · split_ifs <;> rfl
    · apply ih

theorem wideAddress_zero (B : ℝ) (hB : 8≤B) (s i : ℕ) :
    pack (wideAddress B hB s i) 0=pack (address s i) 0 := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    rw [wideAddress,address]
    by_cases hs : s=0
    · subst s
      by_cases hi : i=0 <;> simp [hi,pack,sign,fixed,wideAddress,address]
    · by_cases hi : i<2^s <;> simp [hs,hi,pack,sign,fixed,ih]

theorem wideAddress_gain (B : ℝ) (hB : 8≤B) (s i : ℕ) :
    gain (wideAddress B hB (s+1) i)=(8:ℝ)^s*B := by
  induction s generalizing i with
  | zero => simp [wideAddress,gain]
  | succ s ih =>
    rw [wideAddress]
    simp only [show s+1≠0 by omega,if_false,fixed,gain,ih,pow_succ]
    ring

def wideCode (B : ℝ) (hB : 8≤B) (s i : ℕ) (bits : List Bool) :=
  pack (wideAddress B hB s i) (pack (bits.map fixed) 0)

theorem wideCode_close (B : ℝ) (hB : 8≤B) (s i : ℕ) (bits : List Bool) :
    |wideCode B hB (s+1) i bits-pack (address (s+1) i) 0| ≤
      (8/7:ℝ)/((8:ℝ)^s*B) := by
  have ht : |pack (bits.map fixed) 0|≤(8:ℝ)/7 :=
    pack_bounded _ le_rfl (by norm_num)
  have hg : 0<(8:ℝ)^s*B := by positivity
  unfold wideCode
  rw [show pack (wideAddress B hB (s+1) i) (pack (bits.map fixed) 0)=
      pack (wideAddress B hB (s+1) i) (0+pack (bits.map fixed) 0) by simp,
    pack_add,wideAddress_zero,wideAddress_gain]
  rw [show pack (address (s+1) i) 0 + pack (bits.map fixed) 0 / ((8:ℝ)^s*B) -
    pack (address (s+1) i) 0=pack (bits.map fixed) 0 / ((8:ℝ)^s*B) by ring,
    abs_div,abs_of_pos hg]
  exact div_le_div_of_nonneg_right ht hg.le

def wideWord (B : ℝ) (hB : 8≤B) (s K : ℕ) :=
    wideAddress B hB s 0 ++ List.replicate (K-s) (fixed false)

def wideMark (B : ℝ) (hB : 8≤B) (s j : ℕ) :=
    (3/2:ℝ)/(gain (wideAddress B hB s 0)*(8:ℝ)^j)

theorem wideWord_reads (B : ℝ) (hB : 8≤B) (s i K : ℕ) (before after : List Bool) (b : Bool)
    (hK : s+before.length+2≤K) :
    let w := wideWord B hB s K
    let q := wideCode B hB s i (before++b::after)+wideMark B hB s before.length
    regular w q ∧ slope w q= -sign (fixed b) := by
  let pre := wideAddress B hB s i ++ before.map fixed
  let n := s+before.length
  let l := List.replicate (K-(n+2)) (fixed false)
  let w' := pre++fixed b::fixed false::l
  have hp : pre.map Digit.base=(wideAddress B hB s 0).map Digit.base++List.replicate before.length (8:ℝ) := by
    simp only [pre,List.map_append,wideAddress_bases B hB s i 0,data_bases]
  have hg : gain pre=gain (wideAddress B hB s 0)*(8:ℝ)^before.length := by
    rw [gain_prod,hp,List.prod_append,List.prod_replicate,←gain_prod]
  have hnl : before.length+((K-(n+2))+1+1)=K-s := by dsimp [n] at *; omega
  have hw : w'.map Digit.base=(wideWord B hB s K).map Digit.base := by
    change (pre++fixed b::fixed false::l).map Digit.base=_
    simp only [List.map_append,hp,List.map_cons,l,List.map_replicate,fixed,wideWord,List.append_assoc]
    rw [←List.replicate_succ,←List.replicate_succ,←List.replicate_add,hnl]
  have ht : |pack (after.map fixed) 0| ≤ (3:ℝ)/2 := pack_bounded _ (by norm_num) (by norm_num)
  have h := And.intro (regular_mark pre (fixed b) (fixed false) l ht)
    (slope_mark pre (fixed b) (fixed false) l ht)
  change regular w' _ ∧ slope w' _ = _ at h
  have hc : wideCode B hB s i (before++b::after)=
      pack pre (sign (fixed b)+pack (after.map fixed) 0/(fixed b).base) := by
    simp [wideCode,pre,List.map_append,pack_append,pack]
  dsimp only
  rw [hc,wideMark,←hg]
  exact ⟨(regular_of_bases _ _ hw _).mp h.1,(slope_of_bases _ _ hw _).symm.trans h.2⟩

end CW2.Readout
