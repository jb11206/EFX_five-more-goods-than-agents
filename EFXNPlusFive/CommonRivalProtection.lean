import EFXNPlusFive.CommonRivalActive
import EFXNPlusFive.CommonRivalOrient

/-! The current exterior buys both mixed heads and every actual
interior starting label. The argument is independent in each orientation. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
variable {V : I → Finset G} {l n o : I} {f L pad : G} {π : Equiv.Perm I}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0


theorem transit_closed (cp : c ∈ O p) (sx : InX v O p t s)
    (path : Walk (Transit v A p t m) s l) : value v l {c,u} ≤ value v l (A l) := by
  apply le_of_not_gt
  intro bid
  obtain ⟨e,ce,pp⟩ := split_pair R0.pair cp
  have ep : e ∈ O p := by rw [pp];simp
  by_cases yes : Walk (XArrow v O A p t) i s
  · exact R0.transit_active cp ep ce ((R0.transit_x yes).trans path) bid.le
  obtain ⟨d,L,dx,di,lc,bare,buy,way,_⟩ := R0.x_bare_source R0.slot sx yes
  exact R0.transit_base cp ep ce dx di bare lc (fun n np => by simpa [value] using buy n np)
    ((R0.transit_x way).trans path) bid.le

theorem protection : R0.Protection := by
  refine ⟨fun s sx _ cp => R0.transit_closed cp sx .refl,?_,R0.other_guard,R0.m_E⟩
  intro s sx d lead
  apply le_of_not_gt
  intro bid
  obtain ⟨l,path,ask⟩ := R0.transit_lead sx lead bid
  exact (R0.transit_closed R0.ap sx path).not_gt ask

end Rivals

theorem Fork.oriented_rivals (F : Fork v C rank O p t m h u g c e k) :
    ∃ z x y w q A B σ τ i j, Rivals v C rank O p t m h u g c e k c e z x y w q A B σ τ i j := by
  obtain ⟨a,b,z,x,y,w,q,A,B,σ,τ,i,j,R0⟩ := F.rivals
  obtain ⟨rfl,rfl⟩ := R0.oriented
  exact ⟨z,x,y,w,q,A,B,σ,τ,i,j,R0⟩

#print axioms Rivals.protection
#print axioms Fork.oriented_rivals
end
end EFXNPlusFive.CommonTopMenu
