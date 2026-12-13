import EFXNPlusFive.CommonPaidDispatch
import EFXNPlusFive.CommonXMarket
import EFXNPlusFive.CommonTopTEnd
import EFXNPlusFive.CommonSwapEnd

/-! After all outside and disputed-G cases, the only unresolved input
of this dispatcher is the genuine original R mixed demand in the
already paid-G setting. This module is not the unrestricted endpoint. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G}
  {p t m : I} {rank : I → ℕ} {h u g : G}

theorem TwoLow.common_residual (s : TwoLow v C rank O p t m h u g)
    (finishR : Home v O t m →
      (∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i)) → ¬ HomeMixed v O p t u → False) :
    False := by
  have hm := s.inside
  by_cases gd : ∀ i x, x ∈ O t → value v i {x,g} ≤ value v i (O i)
  · apply s.paid_inside_dispatch gd (finishR hm gd)
    · intro a b j i mix ab ne jz gWant off ip ask
      have ha : a ∈ O p := by rw [ab];simp
      have hb : b ∈ O p := by rw [ab];simp
      obtain ⟨ρ,M⟩ := s.x_market hm mix gd ha hb ne off ip ask jz gWant
      exact M.impossible
    · intro a b F
      obtain ⟨i,ip,c,cp,bid⟩ := s.not_p_only gd
      exact (F.only i ip c cp).not_gt bid
  push Not at gd
  obtain ⟨i,x,xt,bid⟩ := gd
  exact s.inner_g_absurd hm xt bid

#print axioms TwoLow.common_residual
end EFXNPlusFive.CommonTopMenu
