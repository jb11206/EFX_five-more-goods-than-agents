import EFXNPlusFive.CommonRivalTerminal
import EFXNPlusFive.CommonThreeMove

/-! A three-centre physical stock without a price tag. In particular
a padded singleton may have a deletion bill above the highest C atom. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}


namespace Wake
structure Stock (p t m : I) (U : Finset G) (V : I → Finset G) : Prop where
  sep : p ≠ m
  vacant : Other p m t
  cover : ∀ g, g ∉ U → ∃ r, Other p m r ∧ r ≠ t ∧ g ∈ V r
  free : ∀ r, Other p m r → r ≠ t → ∀ g ∈ V r, g ∉ U
  uniq : ∀ r s, Other p m r → Other p m s → r ≠ t → s ≠ t →
    ∀ g ∈ V r, g ∈ V s → r = s

variable {L : I → ℝ} {F : Finset G}
omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem owner (a : ThreeRack v h D p t m U V) : Stock p t m U V :=
  ⟨a.sep,a.vacant,a.cover,a.free,a.uniq⟩

namespace Stock
variable (R0 : Stock p t m U V)
include R0

omit [Fintype I] [Fintype G] in
theorem pad (hr : OffThree p t m r) (xu : x ∈ U) (eq : U = insert x F) (fresh : x ∉ F) :
    Stock p t m F (swapIn V r (insert x (V r))) := by
  have old (j : I) (hj : OffThree p t m j) : x ∉ V j :=
    fun mem => R0.free j hj.1 hj.2 x mem xu
  have enlarged (j : I) (y : G) :
      y ∈ swapIn V r (insert x (V r)) j ↔ y ∈ V j ∨ y=x ∧ j=r := by
    by_cases jr : j=r
    · simp [jr,swapIn_self,or_comm]
    simp [swapIn_off _ jr,jr]
  refine ⟨R0.sep,R0.vacant,?_,?_,?_⟩
  · intro g nf
    by_cases gx : g=x
    · exact ⟨r,hr.1,hr.2,(enlarged _ _).mpr (.inr ⟨gx,rfl⟩)⟩
    obtain ⟨i,oi,it,gi⟩ := R0.cover g (by simp [eq,gx,nf])
    exact ⟨i,oi,it,(enlarged _ _).mpr (.inl gi)⟩
  · intro i oi it g gi
    rcases (enlarged _ _).mp gi with gi|⟨gx,_⟩
    · exact fun gf => R0.free i oi it g gi (by rw [eq];exact mem_insert_of_mem gf)
    rwa [gx]
  intro i j oi oj it jt g gi gj
  rcases (enlarged _ _).mp gi with gi|⟨gx,ir⟩ <;>
    rcases (enlarged _ _).mp gj with gj|⟨gx',jr⟩
  · exact R0.uniq i j oi oj it jt g gi gj
  · exact (old i ⟨oi,it⟩ (gx' ▸ gi)).elim
  · exact (old j ⟨oj,jt⟩ (gx ▸ gj)).elim
  exact ir.trans jr.symm

omit [Fintype I] [Fintype G] in
theorem real (part : Parts U P M T) :
    let H := board V p t m P T M
    (∀ x, ∃ i, x ∈ H i) ∧ (∀ i j x, x ∈ H i → x ∈ H j → i = j) := by
  let H := board V p t m P T M
  have hp : H p = P := by simp [H,board]
  have hm : H m = M := by simp [H,board,R0.sep.symm,R0.vacant.2.symm]
  have ht : H t = T := by simp [H,board,R0.vacant.1]
  have ho (i) (oi : Other p m i) (it : i ≠ t) : H i = V i := by simp [H,board,oi.1,oi.2,it]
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
  change (∀ x, ∃ i, x ∈ H i) ∧ (∀ i j x, x ∈ H i → x ∈ H j → i = j)
  constructor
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

omit [Fintype I] [Fintype G] in
theorem arena (part : Parts U P M T)
    (regM : ∀ i w, Pays v L D i w → Heads v i M w)
    (regT : ∀ i w, Pays v L D i w → Heads v i T w)
    (regV : ∀ i w, Pays v L D i w → ∀ j, OffThree p t m j → Heads v i (V j) w)
    (ma : Pays v L D m (value v m M) ∧ Heads v m P (value v m M))
    (ta : Pays v L D t (value v t T) ∧ Heads v t P (value v t T))
    (out : ∀ i, OffThree p t m i →
      Pays v L D i (value v i (V i)) ∧ Heads v i P (value v i (V i))) :
    Arena v L D (board V p t m P T M) p := by
  obtain ⟨cov,uniq⟩ := R0.real part
  refine ⟨cov,uniq,?_,?_⟩
  · intro i j jp w pay
    by_cases jt : j=t
    · simpa [board,jt,R0.vacant.1] using regT i w pay
    by_cases jm : j=m
    · simpa [board,jm,R0.vacant.2.symm,R0.sep.symm] using regM i w pay
    simpa [board,jp,jt,jm] using regV i w pay j ⟨⟨jp,jm⟩,jt⟩
  intro i ip
  by_cases it : i=t
  · simpa [test,board,it,R0.vacant.1] using ta
  by_cases im : i=m
  · simpa [test,board,im,R0.vacant.2.symm,R0.sep.symm] using ma
  simpa [test,board,ip,it,im] using out i ⟨⟨ip,im⟩,it⟩

end Stock

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem normal (nn : ∀ i g, 0 ≤ v i g)
    (reg : Regular v (fun i => v i h) D K)
    {i : I} {price : ℝ} (pay : Pays v (fun i => v i h) D i price) :
    Heads v i K price := by
  rcases reg with rfl|⟨a,rfl⟩|⟨a,b,rfl,ca,cb⟩
  · exact pay.2
  · exact bare_heads ((nn _ h).trans pay.1)
  exact pair_heads nn ((ca i).trans pay.1) ((cb i).trans pay.1)

omit [Fintype I] [Fintype G] in
theorem arena (R0 : ThreeRack v h D p t m U V) (nn : ∀ i g, 0 ≤ v i g)
    (part : Parts U P M T)
    (regM : Regular v (fun i => v i h) D M)
    (regT : Regular v (fun i => v i h) D T)
    (ma : Pays v (fun i => v i h) D m (value v m M) ∧ Heads v m P (value v m M))
    (ta : Pays v (fun i => v i h) D t (value v t T) ∧ Heads v t P (value v t T))
    (out : ∀ i, OffThree p t m i → Heads v i P (value v i (V i))) :
    Arena v (fun i => v i h) D (board V p t m P T M) p :=
  (owner R0).arena part (fun _ _ => normal nn regM) (fun _ _ => normal nn regT)
    (fun _ _ pay j hj => normal nn (R0.shape j hj.1 hj.2) pay) ma ta
    (fun i hi => ⟨R0.paid i hi.1 hi.2,out i hi⟩)

end Wake
#print axioms Wake.arena
end
end EFXNPlusFive.CommonTopMenu

