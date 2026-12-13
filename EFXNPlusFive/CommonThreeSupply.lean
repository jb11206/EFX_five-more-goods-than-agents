import EFXNPlusFive.CommonThreeRoute
import EFXNPlusFive.CommonRivalReady
import EFXNPlusFive.CommonRivalDelivery
import EFXNPlusFive.CommonRivalQuiet

/-!
# The only possible high suppliers after a positive inside remount [1237 §1]

On the actual chosen inside path, an outside-the-centre receipt is
either the unchanged crossed ticket, the unique new inside pair, or a
bare singleton. The latter cannot supply either high request, using
the three-vacancy split and the exact current prices.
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

theorem Switch.paid_shape (turn : R0.Switch V ρ d)
    (run : Mount v O o (InsideY v O t m) (fun D => D = {a,u}) {a,u} π)
    (or' : OffThree p t m r) (rd : r ≠ d) (ro : π r ≠ o) :
    ∃ α, switched V π o {a,u} r = {α} := by
  have od := R0.x_off_three (Switch.d_in R0 turn)
  have fd := run.fixed d (fun yes => (Switch.d_in R0 turn).2 yes.1)
  have om : OffThree p t m (π r) := by
    by_cases yr : InsideY v O t m r
    · exact R0.y_off (run.stays _ yr)
    rw [run.fixed _ yr];exact or'
  have S := Switch.z_stage R0 turn
  rcases S.shape _ om.1 om.2 with eq|⟨α,bare⟩
  · have same := S.uniq (π r) d om.1 od.1 om.2 od.2 g
      (by rw [eq];simp) (by rw [turn.pose.left turn.slot];simp)
    exact (rd (π.injective (same.trans fd.symm))).elim
  exact ⟨α,by simp [switched,ro,bare]⟩

theorem Switch.paid_supply (turn : R0.Switch V ρ d) (prot : R0.Protection)
    (start : Starting v O t m a u o s)
    (run : Chosen v O o (InsideY v O t m) (fun D => D = {a,u}) {a,u} π)
    (post : W = switched V π o {a,u})
    (clear : Clear (OnSide (OffThree p t m) (Arc v W)))
    (on' : OffThree p t m n) (eq : ({z,y} : Finset G) = {f,e})
    (bid : value v n (W n) < value v n {h,f}) :
    ((∀ k, OffThree p t m k → value v k {b,x,g} ≤ value v k (W k)) ∧
      Walk (OnSide (OffThree p t m) (Arc v W)) d n) ∨
    ∃ j', π j' = o ∧ (∀ k, OffThree p t m k → value v k {a,u} ≤ value v k (W k)) ∧
      Walk (OnSide (OffThree p t m) (Arc v W)) j' n := by
  obtain ⟨r,src,path⟩ := source_path clear n
  have or' := OnSide.backward path on'
  have receipt (k) (ok : OffThree p t m k) : value v k (W r) ≤ value v k (W k) :=
    le_of_not_gt fun high => src k ⟨ok,or',high⟩
  by_cases rd : r = d
  · subst r
    have slot : W d = {b,x,g} := by
      rw [post,R0.run_fixed start run.toMount (fun yes => (Switch.d_in R0 turn).2 yes.1.1)]
      exact turn.pose.left turn.slot
    rw [slot] at receipt
    exact .inl ⟨receipt,path⟩
  by_cases ro : π r = o
  · have here : W r = {a,u} := by simp [post,switched,ro]
    rw [here] at receipt
    exact .inr ⟨r,ro,receipt,path⟩
  obtain ⟨α,bare⟩ := Switch.paid_shape R0 turn run.toMount or' rd ro
  rw [←post] at bare
  have rack : ThreeRack v h {b,x,g} p t m {s,w,h,z,y} W := by
    rw [post];exact Switch.positive_board R0 turn start run.toMount
  have up (k) (_ : OffThree p t m k) : value v k (V k) ≤ value v k (W k) := by
    rw [post];exact y_gain turn.pose.home start.path.1 run.toMount k
  have qs (k) (ok : OffThree p t m k) : v k α ≤ value v k (W k) := by
    simpa only [bare,value,sum_singleton] using receipt k ok
  exact (Switch.bare_post R0 turn prot start rack up clear or' bare qs path eq bid.le).elim

#print axioms Switch.paid_supply
end Rivals
end EFXNPlusFive.CommonTopMenu
