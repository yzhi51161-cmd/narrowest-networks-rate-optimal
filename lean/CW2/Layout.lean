import CW2.Serpentine

noncomputable section
namespace CW2

def turnSign : ℕ → ℝ
  | 0 => 1
  | n+1 => -turnSign n

@[simp] theorem turnSign_succ (i : ℕ) : turnSign (i+1) = -turnSign i := rfl

theorem turnSign_cases (i : ℕ) : turnSign i=1 ∨ turnSign i= -1 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ n ih => rcases ih with h | h <;> simp [turnSign,h]

def startP (P : ℝ) (i : ℕ) := (1-turnSign i)*P/2

theorem startP_step (P : ℝ) (i : ℕ) : startP P (i+1) = startP P i+turnSign i*P := by
  simp only [startP,turnSign_succ]; ring

theorem startP_ends (P : ℝ) (i : ℕ) : startP P i = 0 ∨ startP P i = P := by
  rcases turnSign_cases i with h | h
  · left; simp [startP,h]
  · right; simp [startP,h]; ring

def startX (P : ℝ) (i : ℕ) : ℝ := i*(P+1)

@[simp] theorem startX_succ (P : ℝ) (i : ℕ) :
    startX P (i+1) = startX P i + P+1 := by
  simp only [startX,Nat.cast_add,Nat.cast_one]; ring

def coreLeg (η P : ℝ) (i : ℕ) : Leg := ⟨P,η*P,turnSign i*P⟩
def joinLeg (η P : ℝ) (C : ℕ → ℝ) (i : ℕ) : Leg := ⟨1,C (i+1)-(C i+η*P),0⟩

/-- Complete core/join pairs strictly before row i. -/
def prefixLegs (η P : ℝ) (C : ℕ → ℝ) : ℕ → List Leg
  | 0 => []
  | i+1 => prefixLegs η P C i ++ [coreLeg η P i,joinLeg η P C i]

/-- m+1 rows and m joins. -/
def rowLegs (η P : ℝ) (C : ℕ → ℝ) (m : ℕ) : List Leg :=
  prefixLegs η P C m ++ [coreLeg η P m]

@[simp] theorem prefixLegs_length (η P : ℝ) (C : ℕ → ℝ) (i : ℕ) :
    (prefixLegs η P C i).length = 2*i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [prefixLegs,ih,Nat.mul_add]

@[simp] theorem rowLegs_length (η P : ℝ) (C : ℕ → ℝ) (m : ℕ) :
    (rowLegs η P C m).length = 2*m+1 := by simp [rowLegs]

theorem prefix_sums (η P : ℝ) (C : ℕ → ℝ) (i : ℕ) :
    xLen (prefixLegs η P C i) = startX P i ∧
    qLen (prefixLegs η P C i) = C i-C 0 ∧
    pLen (prefixLegs η P C i) = startP P i := by
  induction i with
  | zero => simp [prefixLegs,xLen,qLen,pLen,startX,startP,turnSign]
  | succ i ih =>
    obtain ⟨hx,hq,hp⟩ := ih
    change (List.map Leg.dx (prefixLegs η P C i)).sum = startX P i at hx
    change (List.map Leg.dq (prefixLegs η P C i)).sum = C i-C 0 at hq
    change (List.map Leg.dp (prefixLegs η P C i)).sum = startP P i at hp
    simp [prefixLegs,xLen,qLen,pLen,hx,hq,hp,coreLeg,joinLeg,startP_step]
    ring_nf <;> simp

theorem rowLegs_span (η P : ℝ) (C : ℕ → ℝ) (m : ℕ) :
    xLen (rowLegs η P C m) = startX P m+P := by
  obtain ⟨hx,_,_⟩ := prefix_sums η P C m
  simpa [rowLegs,xLen,coreLeg] using congrArg (fun t : ℝ => t+P) hx

theorem prefix_pos {η P : ℝ} {C : ℕ → ℝ} (m : ℕ) (hη : 0 < η) (hP : 0 < P)
    (hg : ∀ i < m, C i+η*P < C (i+1)) :
    ∀ z∈prefixLegs η P C m, 0 < z.dx ∧ 0 < z.dq := by
  induction m with
  | zero => simp [prefixLegs]
  | succ n ih =>
    intro z hz
    rw [prefixLegs,List.mem_append] at hz
    rcases hz with hz | hz
    · exact ih (fun i hi => hg i (by omega)) z hz
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨hP,mul_pos hη hP⟩
      · exact ⟨zero_lt_one,sub_pos.mpr (hg n (by omega))⟩

theorem rowLegs_pos {η P : ℝ} {C : ℕ → ℝ} (m : ℕ) (hη : 0 < η) (hP : 0 < P)
    (hg : ∀ i < m, C i+η*P < C (i+1)) :
    ∀ z∈rowLegs η P C m, 0 < z.dx ∧ 0 < z.dq := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact prefix_pos m hη hP hg _ h
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨hP,mul_pos hη hP⟩

theorem prefix_extension (η P : ℝ) (C : ℕ → ℝ) {i m : ℕ} (hi : i ≤ m) :
    ∃ l, prefixLegs η P C m = prefixLegs η P C i ++ l := by
  induction m with
  | zero => have e : i=0 := by omega
            exact ⟨[],by simp [e]⟩
  | succ n ih =>
    by_cases e : i=n+1
    · exact ⟨[],by simp [e]⟩
    · obtain ⟨l,hl⟩ := ih (by omega)
      exact ⟨l++[coreLeg η P n,joinLeg η P C n],by rw [prefixLegs,hl,List.append_assoc]⟩

theorem rowLegs_core (η P : ℝ) (C : ℕ → ℝ) {i m : ℕ} (hi : i ≤ m) :
    ∃ l, rowLegs η P C m = prefixLegs η P C i ++ coreLeg η P i::l := by
  by_cases e : i=m
  · exact ⟨[],by simp [e,rowLegs]⟩
  · obtain ⟨l,hl⟩ := prefix_extension η P C (show i+1≤m by omega)
    exact ⟨joinLeg η P C i::(l++[coreLeg η P m]),by simp [rowLegs,hl,prefixLegs,List.append_assoc]⟩

theorem rowLegs_join (η P : ℝ) (C : ℕ → ℝ) {i m : ℕ} (hi : i < m) :
    ∃ l, rowLegs η P C m = (prefixLegs η P C i ++ [coreLeg η P i]) ++ joinLeg η P C i::l := by
  obtain ⟨l,hl⟩ := prefix_extension η P C (show i+1≤m by omega)
  exact ⟨l++[coreLeg η P m],by simp [rowLegs,hl,prefixLegs,List.append_assoc]⟩

/-- Locate on a closed core or a closed join. Ties at shared endpoints do
not require a particular branch. -/
theorem locate_row {P X : ℝ} (hP : 0 < P) (m : ℕ) (hx : 0 ≤ X) (hend : X ≤ startX P m+P) :
    (∃ i≤m, startX P i ≤ X ∧ X ≤ startX P i+P) ∨
    (∃ i<m, startX P i+P ≤ X ∧ X ≤ startX P (i+1)) := by
  induction m with
  | zero =>
    left; exact ⟨0,by omega,by simpa [startX] using hx,hend⟩
  | succ m ih =>
    by_cases h1 : X ≤ startX P m+P
    · rcases ih h1 with ⟨i,hi,h⟩ | ⟨i,hi,h⟩
      · exact Or.inl ⟨i,by omega,h⟩
      · exact Or.inr ⟨i,by omega,h⟩
    · by_cases h2 : X ≤ startX P (m+1)
      · exact Or.inr ⟨m,by omega,le_of_lt (lt_of_not_ge h1),h2⟩
      · exact Or.inl ⟨m+1,by omega,le_of_lt (lt_of_not_ge h2),hend⟩

/-- A strictly increasing finite list has a uniform positive biassing
slope that is also below a prescribed cylinder margin. -/
theorem choose_row_slope {P margin : ℝ} (hP : 0 < P) (hm : 0 < margin)
    (C : ℕ → ℝ) (m : ℕ) (hc : ∀ i<m, C i<C (i+1)) :
    ∃ η : ℝ, 0 < η ∧ η*P < margin ∧ ∀ i<m, C i+η*P < C (i+1) := by
  induction m with
  | zero => refine ⟨margin/(2*P),by positivity,?_,by simp⟩
            field_simp; linarith
  | succ n ih =>
    obtain ⟨η,hη,hr,hg⟩ := ih (fun i hi => hc i (by omega))
    let b := (C (n+1)-C n)/(2*P)
    have hb : 0 < b := div_pos (sub_pos.mpr (hc n (by omega))) (by positivity)
    refine ⟨min η b,lt_min hη hb,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hP.le).trans_lt hr,?_⟩
    intro i hi
    by_cases h : i=n
    · subst i
      have hle := mul_le_mul_of_nonneg_right (min_le_right η b) hP.le
      have he : b*P=(C (n+1)-C n)/2 := by dsimp [b]; field_simp
      rw [he] at hle; linarith [hc n (by omega)]
    · exact (add_le_add_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hP.le) _).trans_lt (hg _ (by omega))

/-- Vertical coordinate sensitivity of the loaded phase, independent of the
magnitude and sign of the leg's slope. -/
theorem loaded_phase_stable (g h : HingeSum) (X Y : ℝ) :
    |(loader g.run h.run (X,Y)).2-(loader g.run h.run (X,0)).2|
      ≤ slopeBudget h * |Y| := by
  simpa [loader,add_sub_add_left_eq_sub] using h.lipschitz_est (Y+g.run X) (g.run X)

end CW2
