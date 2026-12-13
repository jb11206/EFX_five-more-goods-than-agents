import EFXNPlusFive.CommonThreeInject
import EFXNPlusFive.CommonThreeBare

/-! A bare source outside the Y predecessor set can be discharged
on the true positive mixed board. Its actual slot, whole path and
terminal payment survive the isolated remount. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

theorem three_route (clear : Clear (OnSide (OffThree p t m) (Arc v V)))
    (src : OffThree p t m r) (path : Walk (OnSide (OffThree p t m) (Arc v V)) r n)
    (bid : value v n (V n) ≤ value v n D) :
    ∃ π : Equiv.Perm I, π p = p ∧ π m = m ∧ π t = t ∧
      ∀ i, OffThree p t m i → value v i (V i) ≤ value v i (switched V π r D i) := by
  obtain ⟨π,run⟩ := route clear path
  have fix (i : I) (off : ¬ OffThree p t m i) : π i = i := by
    by_contra ne
    exact off (OnSide.forward (run.along i ne).1 src)
  refine ⟨π,fix p (fun x => x.1.1 rfl),fix m (fun x => x.1.2 rfl),fix t (fun x => x.2 rfl),?_⟩
  intro i _
  by_cases hit : i = n
  · rw [hit];simpa [switched,run.endslot] using bid
  have neq : π i ≠ r := fun eq => hit (π.injective (eq.trans run.endslot.symm))
  rcases run.loose i hit with same|edge
  · simp [switched,same,show i ≠ r from fun eq => neq (same.trans eq)]
  simpa [switched,neq] using edge.2.2.le

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem Switch.bare_post (turn : R0.Switch V ρ l) (prot : R0.Protection)
    (start : Starting v O t m a u d s)
    (rack : ThreeRack v h {b,x,g} p t m {s,w,h,z,y} W)
    (up : ∀ i, OffThree p t m i → value v i (V i) ≤ value v i (W i))
    (clear : Clear (OnSide (OffThree p t m) (Arc v W)))
    (src : OffThree p t m r) (bare : W r = {α})
    (qs : ∀ i, OffThree p t m i → v i α ≤ value v i (W i))
    (path : Walk (OnSide (OffThree p t m) (Arc v W)) r n)
    (eq : ({z,y} : Finset G) = {f,e}) (bid : value v n (W n) ≤ value v n {h,f}) : False := by
  obtain ⟨π,fp,fm,ft,gain⟩ := three_route clear src path bid
  obtain ⟨pw,_,_,mw⟩ := R0.private_prices prot start
  have st := (R0.j_pay_at t).mono start.gains.le
  have ss (i) (oi : OffThree p t m i) := (Switch.s_guard R0 turn prot start i oi).trans (up i oi)
  exact R0.trial.no (rack.bare_exit R0.trial.nn (Switch.s_parts R0 turn start)
    (R0.hz_ne R0.zt) (R0.hz_ne R0.yt) R0.zy (fun i => R0.highest.best i _ (R0.tc R0.zt))
    (fun i => R0.highest.best i _ (R0.tc R0.yt)) (R0.j_pay_p prot start) R0.j_pay_m st R0.j_pay_t
    pw.le mw.le src bare qs ss eq π fp fm ft gain)

theorem Switch.exterior_supply (turn : R0.Switch V ρ l) (prot : R0.Protection)
    (start : Starting v O t m a u d s)
    (src : OffThree p t m r) (bare : V r = {α})
    (qs : ∀ i, OffThree p t m i → v i α ≤ value v i (V i))
    (out : ¬ Leads v O t m a u r)
    (path : Walk (OnSide (OffThree p t m) (Arc v V)) r n)
    (eq : ({z,y} : Finset G) = {f,e}) (bid : value v n (V n) ≤ value v n {h,f}) : False := by
  obtain ⟨W,rack,up,same,_,clear⟩ := Switch.inject_Y R0 turn start
  obtain ⟨out',new⟩ := Switch.transfer R0 turn prot same out path
  exact Switch.bare_post R0 turn prot start rack (fun i _ => up i) clear src
    ((same r out).trans bare) (fun i oi => (qs i oi).trans (up i)) new eq (by rwa [same n out'])

end Rivals
end EFXNPlusFive.CommonTopMenu
