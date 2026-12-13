import EFXNPlusFive.CommonRivals

/-! Three truly vacant positions. All labels outside U occur once on
the other rows. Receipts there may be bare, atom-bounded pairs or D.
The central awards may be larger; each of their deletion bills is
checked at the correct final price. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

def OffThree (p t m i : I) := Other p m i ∧ i ≠ t

structure ThreeRack (v : I → G → ℝ) (h : G) (D : Finset G) (p t m : I)
    (U : Finset G) (V : I → Finset G) : Prop where
  sep : p ≠ m
  vacant : Other p m t
  cover : ∀ g, g ∉ U → ∃ r, Other p m r ∧ r ≠ t ∧ g ∈ V r
  free : ∀ r, Other p m r → r ≠ t → ∀ g ∈ V r, g ∉ U
  uniq : ∀ r s, Other p m r → Other p m s → r ≠ t → s ≠ t →
    ∀ g ∈ V r, g ∈ V s → r = s
  shape : ∀ r, Other p m r → r ≠ t → Regular v (fun i => v i h) D (V r)
  paid : ∀ r, Other p m r → r ≠ t → Pays v (fun i => v i h) D r (value v r (V r))

theorem three_clear {X Y Z : I → Prop} {E : I → I → Prop}
    (xx : Clear (OnSide X E)) (yy : Clear (OnSide Y E))
    (split : ∀ i, Z i → X i ∨ Y i)
    (closed : ∀ i j, Z i → X j → E i j → X i) : Clear (OnSide Z E) := by
  classical
  intro L ne
  by_cases has : ∃ i ∈ L, X i
  · obtain ⟨i,hi,xi⟩ := has
    obtain ⟨j,hj,none⟩ := xx (L.filter X) ⟨i,mem_filter.mpr ⟨hi,xi⟩⟩
    obtain ⟨jl,xj⟩ := mem_filter.mp hj
    refine ⟨j,jl,?_⟩
    intro k kl edge
    have xk := closed k j edge.1 xj edge.2.2
    exact none k (mem_filter.mpr ⟨kl,xk⟩) ⟨xk,xj,edge.2.2⟩
  have inside (i) (hi : i ∈ L) (zi : Z i) : Y i :=
    (split i zi).resolve_left (fun xi => has ⟨i,hi,xi⟩)
  obtain ⟨j,hj,none⟩ := yy L ne
  exact ⟨j,hj,fun k hk e => none k hk ⟨inside k hk e.1,inside j hj e.2.1,e.2.2⟩⟩

namespace ThreeRack
variable (R0 : ThreeRack v h D p t m U V)
include R0

theorem finish (nn : ∀ i g, 0 ≤ v i g) (P M T : Finset G) (part : Parts U P M T)
    (pa : Pays v (fun i => v i h) D p (value v p P))
    (ma : Pays v (fun i => v i h) D m (value v m M))
    (ta : Pays v (fun i => v i h) D t (value v t T))
    (atP : Heads v p M (value v p P) ∧ Heads v p T (value v p P))
    (atM : Heads v m P (value v m M) ∧ Heads v m T (value v m M))
    (atT : Heads v t P (value v t T) ∧ Heads v t M (value v t T))
    (out : ∀ i, Other p m i → i ≠ t →
      Heads v i P (value v i (V i)) ∧ Heads v i M (value v i (V i)) ∧
        Heads v i T (value v i (V i))) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  let H : I → Finset G := fun i => if i = p then P else if i = m then M else if i = t then T else V i
  have hp : H p = P := by simp [H]
  have hm : H m = M := by simp [H,R0.sep.symm]
  have ht : H t = T := by simp [H,R0.vacant.1,R0.vacant.2]
  have ho (i) (oi : Other p m i) (it : i ≠ t) : H i = V i := by simp [H,oi.1,oi.2,it]
  have casesAt (i : I) (x : G) (hx : x ∈ H i) :
      (i = p ∧ x ∈ P) ∨ (i = m ∧ x ∈ M) ∨ (i = t ∧ x ∈ T) ∨
      (Other p m i ∧ i ≠ t ∧ x ∈ V i) := by
    by_cases ip : i = p
    · exact .inl ⟨ip,by rwa [ip,hp] at hx⟩
    by_cases im : i = m
    · exact .inr (.inl ⟨im,by rwa [im,hm] at hx⟩)
    by_cases it : i = t
    · exact .inr (.inr (.inl ⟨it,by rwa [it,ht] at hx⟩))
    exact .inr (.inr (.inr ⟨⟨ip,im⟩,it,by rwa [ho _ ⟨ip,im⟩ it] at hx⟩))
  have ready (i : I) : Pays v (fun i => v i h) D i (value v i (H i)) ∧
      Heads v i P (value v i (H i)) ∧ Heads v i M (value v i (H i)) ∧
        Heads v i T (value v i (H i)) := by
    by_cases ip : i = p
    · rw [ip,hp];exact ⟨pa,self_heads nn _ _,atP⟩
    by_cases im : i = m
    · rw [im,hm];exact ⟨ma,atM.1,self_heads nn _ _,atM.2⟩
    by_cases it : i = t
    · rw [it,ht];exact ⟨ta,atT.1,atT.2,self_heads nn _ _⟩
    rw [ho _ ⟨ip,im⟩ it]
    exact ⟨R0.paid i ⟨ip,im⟩ it,out i ⟨ip,im⟩ it⟩
  apply exists_efx_of_bundles v H
  · intro x
    by_cases xu : x ∈ U
    · rcases (part.cover x).mp xu with xp|xm|xt
      · exact ⟨p,by rwa [hp]⟩
      · exact ⟨m,by rwa [hm]⟩
      exact ⟨t,by rwa [ht]⟩
    obtain ⟨r,orr,rt,xr⟩ := R0.cover x xu
    exact ⟨r,by rwa [ho _ orr rt]⟩
  · intro i j x xi xj
    rcases casesAt _ _ xi with ⟨ip,xp⟩|⟨im,xm⟩|⟨it,xt⟩|⟨oi,it,vi⟩ <;>
      rcases casesAt _ _ xj with ⟨jp,yp⟩|⟨jm,ym⟩|⟨jt,yt⟩|⟨oj,jt,vj⟩
    · exact ip.trans jp.symm
    · exact (part.pt x xp ym).elim
    · exact (part.ph x xp yt).elim
    · exact (R0.free j oj jt x vj ((part.cover x).mpr (.inl xp))).elim
    · exact (part.pt x yp xm).elim
    · exact im.trans jm.symm
    · exact (part.th x xm yt).elim
    · exact (R0.free j oj jt x vj ((part.cover x).mpr (.inr (.inl xm)))).elim
    · exact (part.ph x yp xt).elim
    · exact (part.th x ym xt).elim
    · exact it.trans jt.symm
    · exact (R0.free j oj jt x vj ((part.cover x).mpr (.inr (.inr xt)))).elim
    · exact (R0.free i oi it x vi ((part.cover x).mpr (.inl yp))).elim
    · exact (R0.free i oi it x vi ((part.cover x).mpr (.inr (.inl ym)))).elim
    · exact (R0.free i oi it x vi ((part.cover x).mpr (.inr (.inr yt)))).elim
    exact R0.uniq i j oi oj it jt x vi vj
  intro i j
  obtain ⟨pay,ph,mh,th⟩ := ready i
  by_cases jp : j = p
  · rw [jp,hp];exact ph
  by_cases jm : j = m
  · rw [jm,hm];exact mh
  by_cases jt : j = t
  · rw [jt,ht];exact th
  rw [ho j ⟨jp,jm⟩ jt]
  rcases R0.shape j ⟨jp,jm⟩ jt with eq|⟨x,eq⟩|⟨x,y,eq,hx,hy⟩
  · rw [eq];exact pay.2
  · rw [eq];exact bare_heads ((nn i h).trans pay.1)
  rw [eq];exact pair_heads nn ((hx i).trans pay.1) ((hy i).trans pay.1)

end ThreeRack
end EFXNPlusFive.CommonTopMenu
