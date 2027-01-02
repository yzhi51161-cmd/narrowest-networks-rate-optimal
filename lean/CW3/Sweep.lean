import CW3.Compiler

noncomputable section
namespace CW3
open CW4 Set

structure HingeTerm where
  q : ℝ
  a : ℝ
  b : ℝ

def hinge (x : ℝ) : ℝ := max x 0
def update (d a b : ℝ) (x : V 3) : V 3 :=
  vec3 (x 0+a*hinge (x 2-d)) (x 1+b*hinge (x 2-d)) (hinge (x 2-d))

theorem compiles_update (d a b : ℝ) : Compiles 1 (update d a b) := by
  let A := aff3 1 0 0 0  0 1 0 0  0 0 1 (-d)
  let B := aff3 1 0 a 0  0 1 b 0  0 0 1 0
  have h := (Compiles.mask A ![false,false,true]).seq (Compiles.affine B)
  have he : B ∘ maskMap A ![false,false,true] = update d a b := by
    funext x j; fin_cases j <;> simp [A,B,maskMap,Function.comp_def,update,hinge,sub_eq_add_neg]
  simpa only [he,Nat.add_zero] using h

def sweep (prev : ℝ) : List HingeTerm → V 3 → V 3
  | [], x => x
  | t :: ts, x => sweep t.q ts (update (t.q-prev) t.a t.b x)

theorem compiles_sweep (prev : ℝ) (ts : List HingeTerm) : Compiles ts.length (sweep prev ts) := by
  induction ts generalizing prev with
  | nil =>
    simpa [sweep] using Compiles.affine (AffineMap.id ℝ (V 3))
  | cons t ts ih =>
    simpa [sweep,Function.comp_def,Nat.add_comm] using
      (compiles_update (t.q-prev) t.a t.b).seq (ih t.q)

theorem hinge_shift {s p q : ℝ} (hpq : p ≤ q) :
    hinge (hinge (s-p)-(q-p)) = hinge (s-q) := by
  unfold hinge
  rcases le_total s p with h | h
  · rw [max_eq_right (by linarith : s-p ≤ 0),
        max_eq_right (by linarith : 0-(q-p)≤0),
        max_eq_right (by linarith : s-q≤0)]
  · rw [max_eq_left (by linarith : 0≤s-p)]
    congr 1 <;> ring

def sumA (s : ℝ) (ts : List HingeTerm) : ℝ :=
  (ts.map (fun t => t.a*hinge (s-t.q))).sum
def sumB (s : ℝ) (ts : List HingeTerm) : ℝ :=
  (ts.map (fun t => t.b*hinge (s-t.q))).sum

theorem sweep_clip (prev s : ℝ) (ts : List HingeTerm) (a b : ℝ)
    (hs : ts.Pairwise (fun t u => t.q ≤ u.q))
    (hp : ∀ t ∈ ts, prev ≤ t.q) :
    (sweep prev ts (vec3 a b (hinge (s-prev)))) 0 = a+sumA s ts ∧
    (sweep prev ts (vec3 a b (hinge (s-prev)))) 1 = b+sumB s ts := by
  induction ts generalizing prev a b with
  | nil => simp [sweep,sumA,sumB]
  | cons t ts ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    have ha := hp t (by simp)
    have hst : update (t.q-prev) t.a t.b (vec3 a b (hinge (s-prev))) =
        vec3 (a+t.a*hinge (s-t.q)) (b+t.b*hinge (s-t.q)) (hinge (s-t.q)) := by
      simp only [update,vec3_zero,vec3_one,vec3_two,hinge_shift ha]
    rw [sweep,hst]
    obtain ⟨h1,h2⟩ := ih t.q (a+t.a*hinge (s-t.q)) (b+t.b*hinge (s-t.q)) htail hhead
    constructor
    · rw [h1]; simp [sumA]; ring
    · rw [h2]; simp [sumB]; ring

/-- Initial register is the uncut scalar; no condition on the first knot. -/
theorem sweep_correct (prev s : ℝ) (ts : List HingeTerm) (a b : ℝ)
    (hs : ts.Pairwise (fun t u => t.q ≤ u.q)) :
    (sweep prev ts (vec3 a b (s-prev))) 0 = a+sumA s ts ∧
    (sweep prev ts (vec3 a b (s-prev))) 1 = b+sumB s ts := by
  cases ts with
  | nil => simp [sweep,sumA,sumB]
  | cons t ts =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hs
    have hst : update (t.q-prev) t.a t.b (vec3 a b (s-prev)) =
        vec3 (a+t.a*hinge (s-t.q)) (b+t.b*hinge (s-t.q)) (hinge (s-t.q)) := by
      simp only [update,vec3_zero,vec3_one,vec3_two]
      rw [show s-prev-(t.q-prev)=s-t.q by ring]
    rw [sweep,hst]
    obtain ⟨h1,h2⟩ := sweep_clip t.q s ts (a+t.a*hinge (s-t.q)) (b+t.b*hinge (s-t.q)) ht hh
    constructor
    · rw [h1]; simp [sumA]; ring
    · rw [h2]; simp [sumB]; ring

end CW3
