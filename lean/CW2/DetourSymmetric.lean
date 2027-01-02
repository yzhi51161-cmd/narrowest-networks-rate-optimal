import CW2.DetourAdvance

noncomputable section
namespace CW2

def TailState.relabel {α t t' : ℝ} {c c' v v' : Point}
    (S : TailState α t c v) (ht : t=t') (hc : c=c') (hv : v=v') :
    TailState α t' c' v' := by subst t'; subst c'; subst v'; exact S

@[simp] theorem TailState.relabel_net {α t t' : ℝ} {c c' v v' : Point}
    (S : TailState α t c v) (ht : t=t') (hc : c=c') (hv : v=v') :
    (S.relabel ht hc hv).net=S.net := by subst t'; subst c'; subst v'; rfl

theorem append_detour {α η G P t s : ℝ} (ha : 0<α) (hb : α<1)
    (hη : 0<η) (hG : 0<G) (hP : 0<P) (ht : 0≤t) (hs : s=1 ∨ s= -1)
    (c : Point) (S : TailState α t c (η,s))
    (hqold : ∀ X∈Set.Icc 0 t, (S.net.F (X,0)).1≤c.1) :
    let a := rayAt c (η,s) t (t+P)
    ∃ U : TailState α (t+P+1) (pAdd a (G,0)) (η,-s),
      U.net.cost=S.net.cost+3 ∧
      (∀ X∈Set.Icc 0 (t+P), U.net.F (X,0)=S.net.F (X,0)) ∧
      (∀ X∈Set.Icc (t+P) (t+P+1), 0≤s*((U.net.F (X,0)).2-a.2) ∧
          (U.net.F (X,0)).1≤a.1+G) ∧
      (∀ J : Set ℝ, J⊆Set.Ico 0 (t+P) →
        Nonempty (AffinePatch S.net.F J) → Nonempty (AffinePatch U.net.F J)) := by
  rcases hs with rfl|rfl
  · obtain ⟨U,hc,hpast,hgap,hpatch⟩ := append_up_detour ha hb hη hG hP ht c S hqold
    refine ⟨U,hc,hpast,?_,hpatch⟩
    intro X hx; exact ⟨by simp only [one_mul]; exact sub_nonneg.mpr (hgap X hx).1,(hgap X hx).2⟩
  · let T := S.mirror.relabel rfl rfl (show mirror (η,-1)=(η,1) by simp [mirror])
    have hq : ∀ X∈Set.Icc 0 t, (T.net.F (X,0)).1≤(mirror c).1 := by
      intro X hx
      dsimp only [T]
      rw [TailState.relabel_net,TailState.mirror_eval]
      exact hqold X hx
    obtain ⟨V,hcost,hpast,hgap,hpatch⟩ :=
      append_up_detour ha hb hη hG hP ht (mirror c) T hq
    let a := rayAt c (η,-1) t (t+P)
    have ha' : rayAt (mirror c) (η,1) t (t+P)=mirror a := by
      rw [show (η,1)=mirror (η,-1) by simp [mirror],←mirror_ray]
    have he : mirror (pAdd (rayAt (mirror c) (η,1) t (t+P)) (G,0))=pAdd a (G,0) := by
      rw [ha']
      apply Prod.ext <;> dsimp [mirror,pAdd] <;> ring
    let U := V.mirror.relabel rfl he (show mirror (η,-1)=(η,-(-1)) by rfl)
    have hU (X : ℝ) : U.net.F (X,0)=mirror (V.net.F (X,0)) := by
      dsimp only [U]
      rw [TailState.relabel_net,TailState.mirror_eval]
    have hT (X : ℝ) : T.net.F (X,0)=mirror (S.net.F (X,0)) := by
      dsimp only [T]
      rw [TailState.relabel_net,TailState.mirror_eval]
    refine ⟨U,?_,?_,?_,?_⟩
    · dsimp only [U,T] at *
      simp only [TailState.relabel_net,TailState.mirror_cost] at *
      exact hcost
    · intro X hx
      rw [hU,hpast X hx,hT,mirror_mirror]
    · intro X hx
      rw [hU]
      obtain ⟨hp,hq⟩ := hgap X hx
      have he2 : (rayAt (mirror c) (η,1) t (t+P)).2= -a.2 := congrArg Prod.snd ha'
      have he1 := congrArg Prod.fst ha'
      change (rayAt (mirror c) (η,1) t (t+P)).1=a.1 at he1
      have hp' : -a.2≤(V.net.F (X,0)).2 := he2 ▸ hp
      have hq' : (V.net.F (X,0)).1≤a.1+G := he1 ▸ hq
      change 0≤-(1:ℝ)*(-(V.net.F (X,0)).2-a.2) ∧ (V.net.F (X,0)).1≤a.1+G
      exact ⟨by linarith,hq'⟩
    · intro J hJ hOld
      obtain ⟨p⟩ := hOld
      have hTpatch : Nonempty (AffinePatch T.net.F J) := by
        refine ⟨?_⟩
        dsimp only [T]; rw [TailState.relabel_net]
        exact p.mirror
      obtain ⟨q⟩ := hpatch J hJ hTpatch
      refine ⟨?_⟩
      dsimp only [U]; rw [TailState.relabel_net]
      exact q.mirror

end CW2
