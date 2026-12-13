import EFXNPlusFive.CommonThreeSource
import EFXNPlusFive.CommonRivalPadded
import EFXNPlusFive.CommonRivalDouble

/-! Original Y seats, with t able to take the mixed pair.
A crossed-ticket source either supplies the first high pair with the
comparison at p, or gives the actual second high path to the two-way
split. -/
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

theorem CrossReady.active_old (ready : R0.CrossReady V ρ d r l α)
    (ta : value v t (O t) ≤ value v t {a,u})
    (src : ∀ n, OffThree p t m n → value v n {b,x,g} ≤ value v n (V n))
    (path : Walk (OnSide (OffThree p t m) (Arc v V)) d n)
    (bid : value v n (V n) < value v n {h,z} ∨ value v n (V n) < value v n {h,y}) :
    False := by
  have turn := ready.turn
  have rack := Switch.z_rack R0 turn
  have clear := Switch.original_clear R0 turn
  rcases bid with first|second
  · have od := Switch.active_off R0 turn
    obtain ⟨π,fp,fm,ft,gain⟩ := three_route clear od path first.le
    have tt : Pays v (fun i => v i h) (insert y {b,x,g}) t (value v t {a,u}) := by
      rw [R0.q_reorder]
      exact ⟨(R0.setup.cap t).trans ta,Heads.raise (R0.home_heads R0.initial t .refl) ta⟩
    have mm : Pays v (fun i => v i h) (insert y {b,x,g}) m (value v m {w}) := by
      rw [value,sum_singleton];exact R0.q_pay_m
    have heads := R0.q_heads R0.all_X_K (fun i _ => turn.rise i) src
    have flip : ∀ i, OffThree t p m i → OffThree p t m i :=
      fun _ hi => ⟨⟨hi.2,hi.1.2⟩,hi.1.1⟩
    exact R0.trial.no (rack.flip_pt.compare R0.trial.nn ⟨⟨od.2,od.1.2⟩,od.1.1⟩
      (turn.pose.left turn.slot) ⟨b,by simp⟩ R0.mixed_parts (R0.hz_ne R0.yt)
      R0.zy (fun i => R0.highest.best i _ (R0.tc R0.zt)) R0.ordinary_A
      (.inr (.inl ⟨w,rfl⟩)) tt mm (fun i hi => heads i (flip i hi)) π ft fm fp
      (fun i hi => gain i (flip i hi)))
  exact CrossReady.f_end R0 ready rack (fun _ _ => rfl) (fun i _ => turn.pose.rise i)
    clear path second.le R0.mixed_parts R0.ordinary_A ta

end Rivals
end EFXNPlusFive.CommonTopMenu
