import EFXNPlusFive.CommonInnerGGrow
import EFXNPlusFive.CommonAltExit

/-! Pair-before-return comparison bank. For an omitted index w, run
the actual two-index maximum on T\{w}. Both required G heads are
paid before installing their overlapping triple, and only its real
current position is used by the repaired [1844] exit. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G} {p t m i k : I}
  {rank : I → ℕ} {h u g x w a b c e z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem restricted_active_exit
    (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (ab : O p = {a,b}) (oldb : Whole v O {b,w})
    (ce : O p = {c,e}) (ne : c ≠ e) (hk : Home v O t k)
    (mixed : value v k (O k) < value v k {c,u})
    (wt : w ∈ O t) (xw : x ∈ (O t).erase w)
    (start : Pose v O p t m {x,g} (O m) A σ) (bare : A p = {z}) (zC : z ∉ C)
    (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (pLow : value v p (insert g (O t)) ≤ v p h)
    (cap : v m h ≤ v m z) (bankM : ∀ x ∈ O t, value v m {x,g} ≤ v m z) :
    ∃ B τ, Pose v O p t m {a,w} (O m) B τ ∧ B p = {z} ∧
      Early.Guarded v B (insert g ((O t).erase w)) := by
  classical
  let U := (O t).erase w
  let legal (P : Finset G) (A : I → Finset G) := A p = {z} ∧ ∃ y ∈ U, P = {y,g}
  have seed : ∃ P A σ, Pose v O p t m P (O m) A σ ∧ legal P A :=
    ⟨{x,g},A,σ,start,bare,x,xw,rfl⟩
  obtain ⟨P,B,τ,pose,⟨seat,y,yU,rfl⟩,opt⟩ := choose_inner legal seed
  have yt := mem_of_mem_erase yU
  have two : U.card = 2 := by change ((O t).erase w).card = 2; rw [card_erase_of_mem wt,s.triple]
  obtain ⟨j,eq⟩ := card_eq_one.mp (show (U.erase y).card = 1 by rw [card_erase_of_mem yU,two])
  have jU : j ∈ U.erase y := by simp [eq]
  have jt := mem_of_mem_erase (mem_of_mem_erase jU)
  have jy : j ≠ y := (mem_erase.mp jU).1
  have Ueq : U = {y,j} := (insert_erase yU).symm.trans (congrArg (insert y) eq)
  have deq : insert j ({y,g} : Finset G) = insert g U := by
    rw [Ueq]
    ext q; simp only [mem_insert,mem_singleton]; tauto
  have all := s.g_paid_admitted pose ce ne yt hm hk mixed seat zC priv
    (fun Q A' τ' pose' seat' e => opt Q A' τ' pose' ⟨seat',e⟩)
  have py := all y yU yt
  have pj := all j (mem_of_mem_erase jU) jt
  obtain ⟨V,τ',grown,save,prior,paid,_,_⟩ := s.g_grow pose hm seat zC priv yt jt jy py pj
  rw [deq] at grown paid
  have cheap : Heads v p (insert g U) (v p h) :=
    heads_of_ge s.trial.nn ((mono_value s.trial.nn _ (insert_subset_insert g (erase_subset _ _))).trans pLow)
  have centres := s.g_sponsor_centres pose ce ne yt hm hk mixed seat zC priv
    j (mem_insert_of_mem (mem_erase.mpr ⟨jy,jt⟩))
  have payJ : value v m U ≤ v m z := by
    rw [Ueq]
    have hj : h ≠ j := fun e => (distinct s.paid).2.2 (s.paid.unique _ _ j jt (e ▸ s.at_m))
    exact (major_pair s.trial.nn hj (s.highest.best _ _ ((s.paid.active t (by simp)).2 yt))).trans centres.2.le
  have mHead : Heads v m (insert g U) (v m z) :=
    pad_heads s.trial.nn two payJ (fun x xu => bankM x (mem_of_mem_erase xu))
  obtain ⟨B',τ'',mount,seat',rise,_⟩ := s.alt_exit hm bad ab wt grown save zC priv paid oldb cheap cap mHead
  exact ⟨B',τ'',mount,seat',fun i => Heads.raise (paid i) (rise i)⟩

end TwoLow
#print axioms TwoLow.restricted_active_exit
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G} {p t m i k : I}
  {rank : I → ℕ} {h u g w a b c e : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

/-- A uniform price bound for genuinely sponsored starts is supplied
by the fixed-sponsor low partition, not by an unrelated label. -/
def SponsoredCap (v : I → G → ℝ) (O : I → Finset G) (C : Finset G)
    (p t m : I) (h g : G) : Prop :=
  ∀ x ∈ O t, (∃ j, value v j (O j) < value v j {x,g}) →
    ∀ z A σ, Pose v O p t m {x,g} (O m) A σ → A p = {z} → z ∉ C →
      (∀ j, j ≠ p → v j z ≤ value v j (O j)) →
      v m h ≤ v m z ∧ ∀ y ∈ O t, value v m {y,g} ≤ v m z

theorem r_alternates_paid (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (ab : O p = {a,b}) (oldb : ∀ w ∈ O t, Whole v O {b,w})
    (ce : O p = {c,e}) (ne : c ≠ e) (hk : Home v O t k)
    (mixed : value v k (O k) < value v k {c,u})
    (pLow : value v p (insert g (O t)) ≤ v p h)
    (cap : SponsoredCap v O C p t m h g) :
    ∀ i, Home v O t i → ∀ w ∈ O t, value v i (insert g ((O t).erase w)) ≤ value v i (O i) := by
  classical
  intro i hi w wt
  apply le_of_not_gt
  intro want
  let U := (O t).erase w
  let D := insert g U
  have u2 : U.card = 2 := by change ((O t).erase w).card = 2; rw [card_erase_of_mem wt,s.triple]
  have ng : g ∉ U := fun h => s.spare.free t (mem_of_mem_erase h)
  have dc : D.card = 3 := by change (insert g U).card = 3; rw [card_insert_of_notMem ng,u2]
  have someG : ∃ x ∈ U, ∃ j, value v j (O j) < value v j {x,g} := by
    by_contra! none
    have paid : Early.Guarded v O D := fun i =>
      pad_heads s.trial.nn u2 (s.paid.efx i t w wt) (fun y hy => none y hy i)
    have dSize : 2 ≤ D.card := by omega
    exact (not_lt_of_ge (s.trial.no_local (r:=t) (by simp) s.spare.mem s.spare.free
      (insert_subset_insert g (erase_subset _ _)) dSize paid hi)) want
  obtain ⟨x,xU,j,jBid⟩ := someG
  have xt := mem_of_mem_erase xU
  obtain ⟨z,σ,A,zc,pose,bare,quiet⟩ := s.g_sponsor xt jBid hm
  obtain ⟨hp,Gcap⟩ := cap x xt ⟨j,jBid⟩ z A σ pose bare zc quiet
  obtain ⟨B,τ,mount,bp,guard⟩ :=
    s.restricted_active_exit hm bad ab (oldb w wt) ce ne hk mixed wt xU pose bare zc quiet pLow hp Gcap
  have ac : a ∈ C := (s.paid.active p (by simp)).2 (by rw [ab]; simp)
  have wc : w ∈ C := (s.paid.active t (by simp)).2 wt
  have aw : a ≠ w := fun eq => (distinct s.paid).1
    (s.paid.unique _ _ a (by rw [ab];simp) (eq.symm ▸ wt))
  let J : Finset G := {a,w}
  have subJ : J ⊆ C := by simp [J,insert_subset,ac,wc]
  have q2 : J.card = 2 := card_pair aw
  have h2 : (O m).card = 2 := by rw [s.topPair,card_pair s.hu]
  obtain ⟨subD,wd,dm,dp,part⟩ := s.stock_for_objection wt
  have ud : Disjoint J D := by
    apply disjoint_left.mpr
    intro x xJ xd
    simp only [J,mem_insert,mem_singleton] at xJ
    rcases xJ with rfl|rfl
    · exact disjoint_left.mp dp xd (by rw [ab];simp)
    exact wd xd
  have um : Disjoint J (O m) := by
    apply disjoint_left.mpr
    intro x xJ xm
    simp only [J,mem_insert,mem_singleton] at xJ
    rcases xJ with rfl|rfl
    · exact (distinct s.paid).2.1 (s.paid.unique p m _ (by rw [ab];simp) xm)
    exact (distinct s.paid).2.2 (s.paid.unique t m _ wt xm)
  have patch : Patch C J D (O m) :=
    ⟨⟨q2.ge,subJ⟩,⟨by omega,subD⟩,⟨h2.ge,(s.paid.active m (by simp)).2⟩,
      fun x xj xd => disjoint_left.mp ud xj xd,fun x xj xm => disjoint_left.mp um xj xm,
      fun x xd xm => disjoint_left.mp dm xd xm⟩
  have jp : Early.Guarded v B J := fun i => Heads.raise (pair_guard subJ q2 s.paid.paid i) (mount.rise i)
  have mp : Early.Guarded v B (O m) := fun i => Heads.raise (s.paid.efx i m) (mount.rise i)
  have contra := mount.forbid_home_current s.trial.toSelected patch jp guard mp i hi
  rw [mount.home i hi] at contra
  exact not_lt_of_ge contra want

end TwoLow
#print axioms TwoLow.r_alternates_paid
end EFXNPlusFive.CommonTopMenu

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G} {p t m k : I}
  {rank : I → ℕ} {h u g w a b c e x y z : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

/-- The unrestricted G maximum yields both named exits a+w. In
particular each G query has a genuine disjoint a+f comparison pose. -/
theorem full_g_exits
    (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (ab : O p = {a,b}) (oldb : ∀ w ∈ O t, Whole v O {b,w})
    (ce : O p = {c,e}) (ne : c ≠ e) (hk : Home v O t k)
    (mixed : value v k (O k) < value v k {c,u})
    (xt : x ∈ O t) (start : Pose v O p t m {x,g} (O m) A σ)
    (bare : A p = {z}) (zC : z ∉ C) (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (pLow : value v p (insert g (O t)) ≤ v p h)
    (cap : v m h ≤ v m z) (bankM : ∀ x ∈ O t, value v m {x,g} ≤ v m z) :
    ∃ y ∈ O t, ∀ w ∈ (O t).erase y,
      ∃ B τ, Pose v O p t m {a,w} (O m) B τ ∧ B p = {z} ∧
        ∀ q ∈ O t, Whole v B {q,g} := by
  classical
  let legal (P : Finset G) (A : I → Finset G) := A p = {z} ∧ ∃ y ∈ O t, P = {y,g}
  have seed : ∃ P A σ, Pose v O p t m P (O m) A σ ∧ legal P A :=
    ⟨{x,g},A,σ,start,bare,x,xt,rfl⟩
  obtain ⟨P,B,τ,pose,⟨seat,y,yt,rfl⟩,opt⟩ := choose_inner legal seed
  have all := s.g_paid_admitted pose ce ne yt hm hk mixed seat zC priv
    (fun Q A' τ' pose' seat' e => opt Q A' τ' pose' ⟨seat',e⟩)
  refine ⟨y,yt,?_⟩
  intro w wY
  have wt := mem_of_mem_erase wY
  have yw : y ≠ w := (mem_erase.mp wY).1.symm
  let U := (O t).erase w
  have yU : y ∈ U := mem_erase.mpr ⟨yw,yt⟩
  have two : U.card = 2 := by change ((O t).erase w).card = 2; rw [card_erase_of_mem wt,s.triple]
  obtain ⟨j,eq⟩ := card_eq_one.mp (show (U.erase y).card = 1 by rw [card_erase_of_mem yU,two])
  have jU : j ∈ U.erase y := by simp [eq]
  have jt := mem_of_mem_erase (mem_of_mem_erase jU)
  have jy : j ≠ y := (mem_erase.mp jU).1
  have Ueq : U = {y,j} := (insert_erase yU).symm.trans (congrArg (insert y) eq)
  have deq : insert j ({y,g} : Finset G) = insert g U := by
    rw [Ueq]
    ext q; simp only [mem_insert,mem_singleton]; tauto
  obtain ⟨V,τ',grown,save,prior,paid,up,_⟩ := s.g_grow pose hm seat zC priv yt jt jy
    (all y yt yt) (all j jt jt)
  rw [deq] at grown paid
  have cheap : Heads v p (insert g U) (v p h) :=
    heads_of_ge s.trial.nn ((mono_value s.trial.nn _ (insert_subset_insert g (erase_subset _ _))).trans pLow)
  have centres := s.g_sponsor_centres pose ce ne yt hm hk mixed seat zC priv
    j (mem_insert_of_mem (mem_erase.mpr ⟨jy,jt⟩))
  have payJ : value v m U ≤ v m z := by
    rw [Ueq]
    have hj : h ≠ j := fun e => (distinct s.paid).2.2 (s.paid.unique _ _ j jt (e ▸ s.at_m))
    exact (major_pair s.trial.nn hj (s.highest.best _ _ ((s.paid.active t (by simp)).2 yt))).trans centres.2.le
  have mHead : Heads v m (insert g U) (v m z) :=
    pad_heads s.trial.nn two payJ (fun x xu => bankM x (mem_of_mem_erase xu))
  obtain ⟨B',τ'',mount,seat',rise,_⟩ := s.alt_exit hm bad ab wt grown save zC priv paid (oldb w wt) cheap cap mHead
  exact ⟨B',τ'',mount,seat',fun q qt i => (all q qt qt i).trans ((up i).trans (rise i))⟩

theorem full_g_disjoint
    (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (ab : O p = {a,b}) (oldb : ∀ w ∈ O t, Whole v O {b,w})
    (ce : O p = {c,e}) (ne : c ≠ e) (hk : Home v O t k)
    (mixed : value v k (O k) < value v k {c,u})
    (xt : x ∈ O t) (start : Pose v O p t m {x,g} (O m) A σ)
    (bare : A p = {z}) (zC : z ∉ C) (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (pLow : value v p (insert g (O t)) ≤ v p h)
    (cap : v m h ≤ v m z) (bankM : ∀ x ∈ O t, value v m {x,g} ≤ v m z) :
    ∀ q ∈ O t, ∃ f ∈ (O t).erase q,
      ∃ B τ, Pose v O p t m {a,f} (O m) B τ ∧ B p = {z} ∧ Whole v B {q,g} := by
  obtain ⟨y,yt,bank⟩ := s.full_g_exits hm bad ab oldb ce ne hk mixed xt start bare zC priv pLow cap bankM
  intro q qt
  let U := ((O t).erase y).erase q
  have n : 0 < U.card := by
    have two : ((O t).erase y).card = 2 := by rw [card_erase_of_mem yt,s.triple]
    have one := pred_card_le_card_erase (s:= (O t).erase y) (a:=q)
    change 0 < (((O t).erase y).erase q).card
    omega
  obtain ⟨f,hf⟩ := card_pos.mp n
  obtain ⟨B,τ,pose,same,paid⟩ := bank f (mem_of_mem_erase hf)
  exact ⟨f,mem_erase.mpr ⟨(mem_erase.mp hf).1,mem_of_mem_erase (mem_of_mem_erase hf)⟩,
    B,τ,pose,same,paid q qt⟩

end TwoLow
#print axioms TwoLow.full_g_exits
#print axioms TwoLow.full_g_disjoint
end EFXNPlusFive.CommonTopMenu
