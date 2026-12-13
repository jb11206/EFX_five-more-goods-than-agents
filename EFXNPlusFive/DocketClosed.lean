import EFXNPlusFive.DocketBridge
import EFXNPlusFive.CrossSpare
import EFXNPlusFive.CrossGenuine

/-!
# Closing both free-hole entrances

The displaced distinguished label either is or is not the original
spare. The two alternatives use the same initial physical docket.
No support hypothesis is added to either entrance.
-/

namespace EFXNPlusFive.PositiveFrontier

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

theorem docket_closed : DocketTarget I G := by
  intro v C f W s P N U r E B Z e p q t d x y b l m α X w R z k a
  by_cases bd : b = d
  · exact a.spare_closed bd
  exact a.genuine bd a.confined

/-- The full labelled theorem now needs only the common entrance. -/
theorem of_common (common : CommonTarget I G) : ExactStatement I G :=
  of_joint_dischargers common docket_closed

#print axioms docket_closed
#print axioms of_common
end EFXNPlusFive.PositiveFrontier
