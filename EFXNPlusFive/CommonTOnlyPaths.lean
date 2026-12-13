import EFXNPlusFive.CommonTOnlyDemand
import EFXNPlusFive.CommonBPost
import EFXNPlusFive.CommonFirst

/-! Work with the actual first outside singleton. Its suffix can be
mounted together with the untouched old t-only path while p and m
remain free to receive the central packets. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C K J P T M : Finset G}
  {p t m i j r : I} {rank : I → ℕ} {h u g z : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem exterior_private (hm : Home v O t m) (off : ¬ Home v O t i) (ip : i ≠ p) :
    ∃ r z, r ∉ ({p,t,m} : Finset I) ∧ z ∉ C ∧ O r = {z} ∧
      Arc v O p r ∧ Home v O r i ∧ ∀ j, j ≠ p → v j z ≤ value v j (O j) := by
  obtain ⟨r,z,rd,zc,old,first,last,quiet⟩ := s.trial.private_first ip.symm (by
    intro r rd path
    simp only [mem_insert,mem_singleton] at rd
    rcases rd with rfl|rfl|rfl
    · rfl
    · exact (off path).elim
    exact (off (hm.trans path)).elim)
  exact ⟨r,z,rd,zc,old,first,last,fun j jp => by simpa [old,value] using quiet j jp⟩

theorem exterior_private_routes (hm : Home v O t m) (off : ¬ Home v O t i)
    (rr : r ∉ ({p,t,m} : Finset I)) (ri : Home v O r i) (jz : TOnly v O p t m j)
    (iBid : value v i (O i) ≤ value v i K) (jBid : value v j (O j) ≤ value v j T) :
    ∃ σ : Equiv.Perm I, σ p = p ∧ σ m = m ∧ σ i = r ∧ σ j = t ∧
      ∀ l, l ≠ p → l ≠ m →
        value v l (O l) ≤ value v l (board (swapIn O r K) p t m P T M (σ l)) := by
  classical
  have ir : ¬ Home v O m i := fun path => off (hm.trans path)
  obtain ⟨σ,si,sj,sm,moved⟩ := two_turns s.trial.clear ri jz.1 off ir jz.2.2
  simp only [mem_insert,mem_singleton,not_or] at rr
  obtain ⟨pt,pm,tm⟩ := distinct s.paid
  have sp : σ p = p := by
    let e := σ.symm p
    have ep : σ e = p := σ.apply_symm_apply p
    have ei : e ≠ i := fun eq => rr.1 (si.symm.trans (eq ▸ ep))
    have ej : e ≠ j := fun eq => pt (ep.symm.trans (eq ▸ sj))
    rcases moved e ei ej with eq|edge
    · exact (congrArg σ (eq.symm.trans ep)).symm.trans ep
    have oe : Arrow v O e p := ep ▸ edge
    exact ((s.psource e).not_gt oe).elim
  refine ⟨σ,sp,sm,si,sj,?_⟩
  intro l lp lm
  by_cases li : l = i
  · rw [li,si]; simpa [board,swapIn,rr.1,rr.2.1,rr.2.2] using iBid
  by_cases lj : l = j
  · rw [lj,sj]; simpa [board,pt.symm] using jBid
  have np : σ l ≠ p := fun e => lp (σ.injective (e.trans sp.symm))
  have nt : σ l ≠ t := fun e => lj (σ.injective (e.trans sj.symm))
  have nm : σ l ≠ m := fun e => lm (σ.injective (e.trans sm.symm))
  have nr : σ l ≠ r := fun e => li (σ.injective (e.trans si.symm))
  simp only [board,ite_eq_right np,ite_eq_right nt,ite_eq_right nm,swapIn_off _ nr]
  rcases moved l li lj with fix|edge
  · rw [fix]
  exact edge.le

end TwoLow
#print axioms TwoLow.exterior_private
#print axioms TwoLow.exterior_private_routes
end EFXNPlusFive.CommonTopMenu
