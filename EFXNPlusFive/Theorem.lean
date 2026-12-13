import EFXNPlusFive.DocketClosed
import EFXNPlusFive.CommonResidual
import EFXNPlusFive.CommonRivalEntry
import EFXNPlusFive.CommonRivalJoin
import EFXNPlusFive.CommonRivalNoStart
import EFXNPlusFive.CommonThreePaid
import EFXNPlusFive.CommonThreeExpensive

/-! # EFX for five more goods than agents

The root declaration is stated on the original finite labelled types
and their original nonnegative real prices. The generic reduction is
internal: no strictness or tie-breaking assumption survives. -/

namespace EFXNPlusFive
open CommonTopMenu

theorem excess_five {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G] :
    ExactStatement I G := by
  classical
  apply PositiveFrontier.of_common
  intro v C _ rank O p t m h u g s
  apply s.common_residual
  intro hm pd bad
  obtain ⟨a,b,k,z,x,y,w,q,A,B,σ,τ,i,j,R0⟩ := s.reached_rival hm pd bad
  apply R0.join_endings
  · intro V ρ d r l L ready protect none
    exact Rivals.CrossReady.no_start R0 ready protect none
  · intro V ρ d r l L ready protect s f start pay
    exact Rivals.CrossReady.paid_p R0 ready protect start pay
  · intro V ρ d r l L ready protect s f start best high
    exact Rivals.CrossReady.expensive R0 ready protect start best high

#print axioms excess_five
end EFXNPlusFive
