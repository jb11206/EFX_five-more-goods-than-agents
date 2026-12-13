import EFXNPlusFive.CommonThreeSource
import EFXNPlusFive.CommonThreeExistsHigh
import EFXNPlusFive.CommonRivalDouble

/-! Positive mixed inside requests where p prices a+u above the
best eligible actual t-start. No unseated label or price replacement:
the high demand is selected before the Y remount and only paths
disjoint from its exact predecessor set are carried across. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem CrossReady.expensive (ready : R0.CrossReady V ρ l r n α) (prot : R0.Protection)
    (start : Starting v O t m a u d s)
    (best : ∀ d' f', Starting v O t m a u d' f' → v p f' ≤ v p s)
    (high : v p s < value v p {a,u}) : False := by
  have turn := ready.turn
  obtain ⟨o,oo,first|second⟩ := Switch.exists_high R0 turn prot start
  · obtain ⟨pay,path⟩ := Switch.high_source R0 turn prot start best high oo
      (show ({z,y} : Finset G) = {z,y} from rfl) first.le
    exact Switch.compare_z R0 turn prot start (Switch.z_rack R0 turn)
      (fun _ _ => le_rfl) (Switch.original_clear R0 turn) rfl pay path first.le R0.mixed_parts
      (.inr (.inr ⟨a,u,rfl,fun i => R0.highest.best i a (R0.pc R0.ap),
        fun i => R0.highest.best i u R0.uc⟩)) high.le
  obtain ⟨_,path⟩ := Switch.high_source R0 turn prot start best high oo
    (pair_comm z y) second.le
  obtain ⟨W,rack,up,same,sameX,clear⟩ := Switch.inject_Y R0 turn start
  have outside : ¬ Leads v O t m a u l := fun leads => (Switch.active_x R0 turn).2 leads.1.1
  obtain ⟨last,travel⟩ := Switch.transfer R0 turn prot same outside path
  have bid : value v o (W o) ≤ value v o {h,y} := by rw [same o last];exact second.le
  exact CrossReady.f_end R0 ready rack sameX (fun d _ => (turn.pose.rise d).trans (up d))
    clear travel bid (Switch.s_parts R0 turn start) (.inr (.inl ⟨s,rfl⟩))
    (by simpa only [value,sum_singleton] using start.gains.le)

end Rivals
end EFXNPlusFive.CommonTopMenu
