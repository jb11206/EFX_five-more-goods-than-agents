import EFXNPlusFive.CommonRivalQuiet
import EFXNPlusFive.CommonThreeInject

/-! A surviving original high request: otherwise its two payments
persist after the protected A suffix, contradicting the quiet exit. -/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s d n : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem Switch.exists_high (turn : R0.Switch V ρ l) (prot : R0.Protection)
    (start : Starting v O t m a u d f) :
    ∃ i, OffThree p t m i ∧
      (value v i (V i) < value v i {h,z} ∨ value v i (V i) < value v i {h,y}) := by
  by_contra! none
  obtain ⟨W,rack,gain,_⟩ := Switch.inject_Y R0 turn start
  exact R0.quiet_finish rack start turn prot
    (fun i oi => (none i oi).1.trans (gain i))
    (fun i oi => (none i oi).2.trans (gain i))
    (fun i _ => (turn.pose.rise i).trans (gain i))

#print axioms Switch.exists_high
end Rivals
end EFXNPlusFive.CommonTopMenu
