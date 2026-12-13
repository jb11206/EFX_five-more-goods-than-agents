import EFXNPlusFive.CommonRivalOrient

/-! The last shared-favourite branch reaches a correctly oriented pair
of independently funded rival starts. No common private label or
common cut is imposed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G} {rank : I → ℕ}
  {h u g : G} {p t m : I}

theorem TwoLow.reached_rival (s : TwoLow v C rank O p t m h u g)
    (hm : Home v O t m)
    (pd : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i))
    (bad : ¬ HomeMixed v O p t u) :
    ∃ a b k z x y w q A B σ τ i j,
      Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j := by
  let G0 : InsideGate v C rank O p t m h u g := ⟨s,hm,bad,pd⟩
  obtain ⟨c,e,k,F⟩ := G0.fork
  obtain ⟨a,b,z,x,y,w,q,A,B,σ,τ,i,j,R0⟩ := F.rivals
  obtain ⟨ca,eb⟩ := R0.oriented
  subst c
  subst e
  exact ⟨a,b,k,z,x,y,w,q,A,B,σ,τ,i,j,R0⟩

#print axioms TwoLow.reached_rival
end EFXNPlusFive.CommonTopMenu
