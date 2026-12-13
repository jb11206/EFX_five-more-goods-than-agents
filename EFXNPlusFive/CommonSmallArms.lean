import EFXNPlusFive.CommonSmallFirst
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l n o : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d α β γ δ θ : G} {Y : Finset I}


namespace SmallArms

end SmallArms
open SmallArms

namespace SwapTable
variable (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem inside_menu (jp : ¬ Home v O p j) (ask : value v j (O j) < value v j {a,g})
    (nA : Lead v O C p t m n j γ) (tn : Home v O t n) (tp : value v t (O t) < v t γ)
    (qt : PrivateAt v O t γ) (rU : Lead v O C p t m r i β)
    (buy : value v i (O i) < value v i {u,y})
    (tr : Home v O t r) (tb : value v t (O t) < v t β)
    (caseR : PrivateAt v O t β ∨ value v p (O p) < v p β)
    (cap : v m h ≤ v m z)
    (ec : e ∈ ({a,g} : Finset G)) (old : Pose v O p t m {e,w} (O m) A σ)
    (az : A p = {z}) : False := by
  obtain ⟨d,dc,ed,hd,db,more⟩ := s.opposite ec
  obtain ⟨ew,pair,core,dis,cut⟩ := s.companion_stock ec dc ed
  have uc := s.small_stock.1
  have ub : Disjoint ({u,y} : Finset G) {z,h,b,x,d} :=
    disjoint_insert_right.mpr ⟨fun hz => s.zc (uc hz),cut⟩
  have start := from_pose s.toTwoLow s.hm old az (card_pair ew) pair core dis
  have keep : ({z,h,b,x,d} : Finset G) ⊆ {z,u,y,h,b,x,d} :=
    insert_subset_insert z ((subset_insert y _).trans (subset_insert u _))
  obtain ⟨V,L,still⟩ := start.send s.trial.clear rU.path rU.clear
    (fun i hi => old.home i (tr.trans hi.1)) rU.bare rU.ext buy.le
    (card_pair s.uy) uc (by simp [insert_subset]) keep ub
  have pt := (distinct s.paid).1
  have charge := s.priv t pt.symm
  have zb : z ≠ β := fun eq => tb.not_ge (eq ▸ charge)
  rcases caseR with quiet|expensive
  · exact s.duo_exit L s.zc rU.ext zb (by simp) (by simp) (by simp) (by simp) (by simp)
      s.ph tb.le s.priv quiet
  have zg : z ≠ γ := fun eq => tp.not_ge (eq ▸ charge)
  have bg : β ≠ γ := fun eq => expensive.not_ge (eq.symm ▸ qt p pt)
  have pr : Home v O p r := .single (by simpa only [Arrow,rU.bare,value,sum_singleton] using expensive)
  have agree (l) (hl : Corridor v O n j l) : V l = O l :=
    (still l (fun hit => jp ((pr.trans hit.1).trans hl.2))).trans (old.home l (tn.trans hl.1))
  have dcore : d ∈ C := core (by simp)
  have high : ({h,d} : Finset G) ⊆ C := by simp [insert_subset,s.highest.label,dcore]
  have hβ : h ≠ β := fun e' => rU.ext (e' ▸ s.highest.label)
  have dβ : d ≠ β := fun e' => rU.ext (e' ▸ dcore)
  have room : Disjoint ({h,d} : Finset G) {β,z,b} :=
    disjoint_insert_left.mpr
      ⟨by simp [hβ,(s.zn s.highest.label).symm,s.s_hb],
       disjoint_singleton_left.mpr (by simp [dβ,(s.zn dcore).symm,db])⟩
  obtain ⟨W,R,_⟩ := L.send s.trial.clear nA.path nA.clear agree nA.bare nA.ext
    (ask.le.trans (more j)) (card_pair hd) high (by simp [insert_subset])
    (insert_subset (by simp) (by simp [insert_subset])) room
  exact s.trio_exit R s.zc rU.ext nA.ext zb zg bg (by simp) (by simp) (by simp) (by simp)
    s.ph cap tp.le expensive.le tb.le s.priv qt

theorem small_left (jt : j ≠ t) (jp : ¬ Home v O p j)
    (ask : value v j (O j) < value v j {a,g}) (cap : v m h ≤ v m z)
    (pairs : ∀ r ∈ O t, ∃ e ∈ ({a,g} : Finset G), ∃ A σ,
      Pose v O p t m {e,r} (O m) A σ ∧ A p = {z}) (ip : i ≠ p) (it : i ≠ t) :
    value v i {u,y} ≤ value v i (O i) := by
  apply le_of_not_gt
  intro buy
  obtain ⟨n,γ,nA,tn,tp,qt⟩ := s.arm_lead jt jp ask
  obtain ⟨r,β,rU,first|second⟩ := s.u_lead ip it buy
  · exact s.outside_menu jp ask nA tp qt rU buy first.1 first.2
  obtain ⟨tr,tb,caseR⟩ := second
  obtain ⟨e,ec,A,σ,old,az⟩ := pairs w s.wt
  exact s.inside_menu jp ask nA tn tp qt rU buy tr tb caseR cap ec old az

theorem small_arms (jt : j ≠ t) (jp : ¬ Home v O p j)
    (ask : value v j (O j) < value v j {a,g}) (cap : v m h ≤ v m z)
    (pairs : ∀ r ∈ O t, ∃ e ∈ ({a,g} : Finset G), ∃ A σ,
      Pose v O p t m {e,r} (O m) A σ ∧ A p = {z}) :
    ∀ i, i ≠ p → i ≠ t → ∀ r ∈ (O t).erase x, value v i {u,r} ≤ value v i (O i) := by
  intro i ip it r hr
  rw [s.yz,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact s.small_left jt jp ask cap pairs ip it
  exact s.rev.small_left jt jp ask cap pairs ip it

end SwapTable
#print axioms SwapTable.small_arms
end EFXNPlusFive.CommonTopMenu
