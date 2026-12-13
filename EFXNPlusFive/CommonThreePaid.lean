import EFXNPlusFive.CommonThreePaidStage
import EFXNPlusFive.CommonThreeExitY

/-!
# Complete paid-p positive-start case [1237 §1, as corrected in 1843]

The same chosen inside assignment and the same source produce either
a first high request or a second one with all first requests paid.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o j' : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s L α : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem CrossReady.paid_p (ready : R0.CrossReady V ρ d r l L)
    (prot : R0.Protection) (start : Starting v O t m a u o s)
    (paid_p : value v p {a,u} ≤ v p s) : False := by
  obtain ⟨π,run⟩ := start.chosen R0.trial
  obtain ⟨j',ar,guard,claim⟩ := CrossReady.paid_stage R0 ready prot start run rfl
  rcases claim with ⟨n,path,bid⟩|⟨hz,n,path,bid⟩
  · exact Switch.y_z_exit R0 ready.turn prot start run paid_p ar guard path bid
  exact Switch.y_y_exit R0 ready.turn prot start run paid_p ar guard hz path bid

#print axioms CrossReady.paid_p
end Rivals
end EFXNPlusFive.CommonTopMenu
