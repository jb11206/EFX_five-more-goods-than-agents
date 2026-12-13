import EFXNPlusFive.CommonSmallMenus
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l n o : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d α β γ δ θ : G} {Y : Finset I}


namespace SmallArms

structure Lead (v : I → G → ℝ) (O : I → Finset G) (C : Finset G)
    (p t m r j : I) (q : G) : Prop where
  bare : O r = {q}
  ext : q ∉ C
  path : Home v O r j
  clear : ∀ i, Corridor v O r j i → i ∉ ({p,t,m} : Finset I)

def PrivateAt (v : I → G → ℝ) (O : I → Finset G) (p : I) (q : G) : Prop :=
  ∀ i, i ≠ p → v i q ≤ value v i (O i)

theorem lead_old (s : TwoLow v C rank O p t m h u g)
    (hr : r ∉ ({p,t,m} : Finset I)) (bare : O r = {q}) (qc : q ∉ C)
    (path : Home v O r j) (mj : ¬ Home v O m j) : Lead v O C p t m r j q := by
  refine ⟨bare,qc,path,?_⟩
  rintro i ⟨ri,ij⟩ hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with e|e|e
  · have eq := s.psource.no_entry (e ▸ ri)
    exact hr (by simp [eq])
  · have eq := s.tsource.no_entry (e ▸ ri)
    exact hr (by simp [eq])
  exact mj (e ▸ ij)


end SmallArms
open SmallArms

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem arm_lead (jt : j ≠ t) (jp : ¬ Home v O p j)
    (ask : value v j (O j) < value v j {a,g}) :
    ∃ r α, Lead v O C p t m r j α ∧ Home v O t r ∧
      value v t (O t) < v t α ∧ PrivateAt v O t α := by
  have dear := ask.trans_le (major_pair s.trial.nn s.toTwoLow.hg (s.highest.best j _ s.ac))
  have jm : ¬ Home v O m j := fun path => dear.not_ge (s.toTwoLow.shut_m _ path)
  obtain ⟨r,α,hr,ac,bare,edge,path,privateRow⟩ := s.trial.private_first jt.symm (by
    intro k hk reach
    simp only [mem_insert,mem_singleton] at hk
    exact (hk.resolve_left (fun e => jp (e ▸ reach))).resolve_right (fun e => jm (e ▸ reach)))
  exact ⟨r,α,lead_old s.toTwoLow hr bare ac path jm,.single edge,
    by simpa only [Arc,bare,value,sum_singleton] using edge,
    fun i it => by simpa only [bare,value,sum_singleton] using privateRow i it⟩

/-- Choose any source among non-central ancestors; no longest-path
order is necessary. Its only possible incoming strict edges come
from p and t. If t can reach this source, t is a direct predecessor. -/
theorem u_lead (ip : i ≠ p) (it : i ≠ t)
    (ask : value v i (O i) < value v i {u,y}) :
    ∃ r β, Lead v O C p t m r i β ∧
      ((value v p (O p) < v p β ∧ PrivateAt v O p β) ∨
       (Home v O t r ∧ value v t (O t) < v t β ∧
         (PrivateAt v O t β ∨ value v p (O p) < v p β))) := by
  classical
  have expensive : Arrow v O i m := by
    unfold Arrow
    rw [s.topPair]
    apply ask.trans_le
    rw [pair_comm u y]
    exact major_pair s.trial.nn s.toTwoLow.hu (s.highest.best i _ s.yc)
  have mi : ¬ Home v O m i := fun path => no_loop s.trial.clear path expensive
  have im : i ≠ m := fun e => mi (e.symm ▸ (.refl : Home v O m m))
  let X := univ.filter (fun r => r ∉ ({p,t,m} : Finset I) ∧ Home v O r i)
  have mem (r) : r ∈ X ↔ r ∉ ({p,t,m} : Finset I) ∧ Home v O r i := by simp [X]
  obtain ⟨r,hr,src⟩ := s.trial.clear X ⟨i,(mem i).mpr ⟨by simp [ip,it,im],.refl⟩⟩
  obtain ⟨rn,path⟩ := (mem r).mp hr
  obtain ⟨β,bc,bare⟩ := s.paid.bare r rn
  have price (k : I) (kp : k ≠ p) (kt : k ≠ t) : v k β ≤ value v k (O k) := by
    apply le_of_not_gt
    intro bid
    have edge : Arc v O k r := by simpa only [Arc,bare,value,sum_singleton] using bid
    have walk : Home v O k i := .head edge path
    have km : k ≠ m := fun e => mi (e ▸ walk)
    exact src k ((mem k).mpr ⟨by simp [kp,kt,km],walk⟩) edge
  refine ⟨r,β,lead_old s.toTwoLow rn bare bc path mi,?_⟩
  by_cases tr : Home v O t r
  · have want : value v t (O t) < v t β := by
      cases tr with
      | refl => exact (rn (by simp)).elim
      | @tail k _ tk edge =>
        have kt : k = t := by
          by_contra ne
          have kp : k ≠ p := fun e => (distinct s.paid).1 (s.psource.no_entry (e ▸ tk)).symm
          exact (price k kp ne).not_gt (by simpa only [Arrow,bare,value,sum_singleton] using edge)
        subst k
        simpa only [Arrow,bare,value,sum_singleton] using edge
    refine Or.inr ⟨tr,want,?_⟩
    by_cases pg : value v p (O p) < v p β
    · exact Or.inr pg
    exact Or.inl (fun k kt => by
      by_cases kp : k = p
      · subst k; exact le_of_not_gt pg
      exact price k kp kt)
  have quiet : PrivateAt v O p β := by
    intro k kp
    by_cases kt : k = t
    · subst k
      exact le_of_not_gt (fun e => tr (.single (by simpa only [Arrow,bare,value,sum_singleton] using e)))
    exact price k kp kt
  refine Or.inl ⟨?_,quiet⟩
  by_contra! cheap
  apply rn
  apply s.trial.source_active
  intro k
  rw [bare,value,sum_singleton]
  by_cases kp : k = p
  · subst k;exact cheap
  exact quiet k kp

end SwapTable
#print axioms SwapTable.arm_lead
#print axioms SwapTable.u_lead
end EFXNPlusFive.CommonTopMenu
