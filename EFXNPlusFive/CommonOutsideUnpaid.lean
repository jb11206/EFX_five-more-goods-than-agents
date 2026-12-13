import EFXNPlusFive.CommonHighReturn
import EFXNPlusFive.CommonReverseCut

/-! Complete original-price exclusion [1467]. A single disputed g
offer would force opposite strict price bounds on the same p-cone row.
No mixed-payment premise or assumed exterior assignment remains. -/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {O : I → Finset G}
  {h u g : G} {p t m : I} {rank : I → ℕ}

theorem Outside.g_paid (s : Outside v C rank O p t m h u g) :
    ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i) := by
  intro i x hx
  apply le_of_not_gt
  intro bid
  obtain ⟨a,b,σ,w,start⟩ := s.unpaid_start hx bid
  obtain ⟨j,off,_,mixed⟩ := start.old_dispute
  obtain ⟨k,path,high⟩ := s.reverse_cut hx bid
  exact high.not_ge (s.reverse_low hx bid start.carried mixed off.1 k path).le

theorem g_paid_outside (s : TwoLow v C rank O p t m h u g) (out : ¬ Home v O t m) :
    ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i) :=
  (show Outside v C rank O p t m h u g from ⟨s,out⟩).g_paid

#print axioms Outside.g_paid
#print axioms g_paid_outside
end EFXNPlusFive.CommonOutside
