import EFXNPlusFive.CommonTrim
import EFXNPlusFive.CommonInner
import EFXNPlusFive.CommonTopFirst

/-!
# Forced active source above the retained threshold [1456] §1

A high affordable proper packet in the pool rules out both a guarded
terminal and an actual bare supply. This is independent of the location
of m relative to the opposite source and of any other mixed guard.
-/
namespace EFXNPlusFive.CommonReach
open Finset CommonTopMenu CommonTopRepair CommonJoint
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q T M J : Finset G} {O A B : I → Finset G}
  {h x z : G} {p d m s k : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

/-- Actual position after an active supply; no retroactive charge of J
to original prices on the exterior. -/
structure Award (v : I → G → ℝ) (C : Finset G) (O : I → Finset G) (p d m : I)
    (h : G) (P T : Finset G) (A : I → Finset G)
    (J : Finset G) (B : I → Finset G) (τ : Equiv.Perm I) : Prop where
  sub : J ⊂ T
  width : 2 ≤ J.card
  paid : Early.Guarded v A J
  claim : ∃ i, ¬ Home v O d i ∧ value v i (A i) < value v i J
  whole : Whole v A P
  rise : Rise v A B
  pose : Pose v O p d m J (O m) B τ
  prior : Prior v C J h O d A

namespace Setup
variable (a : Setup v C rank O p d m h)
include a

theorem high_request (pose : Pose v O p d m P (O m) A σ)
    (parts : Parts C P T (O m)) (pc : P.card = 2) (guard : HomeGuard v O d P)
    (sub : Q ⊂ T) (qc : 2 ≤ Q.card) (paid : Early.Guarded v A Q)
    (path : Home v O d k) (high : v k h ≤ value v k Q) :
    ∃ J B τ, Award v C O p d m h P T A J B τ := by
  have pC : P ⊆ C := parts.swap.core_middle
  have pg : Early.Guarded v A P := a.guard_pair pC pc pose.rise
  have pay (i : I) := a.pair_heads_at pC pc i
  rcases pose.proper_request a.state.toSelected a.state.nn pg (a.guard_m pose.rise)
      a.inside T parts.core_middle (fun U ut uc => parts.into pc.ge uc a.two.ge ut) with
    done|⟨J,i,s,B,js,jc,jg,out,bid,src,step,who⟩
  · have kt := high.trans (mono_value a.state.nn k sub.le)
    exact (not_lt_of_ge kt ((a.full_low pose parts pg done
      ⟨k,kt,fun y hy => (pay k y hy).trans kt⟩
      (.inl (fun i y hy => (pay i y hy).trans (a.cap i))) k path).2)).elim
  obtain ⟨x,_,stock⟩ := a.choose_stock parts pc.ge js jc
  rcases who with sp|⟨z,zc,old,_⟩
  · obtain ⟨τ,new⟩ := pose.shift_left sp step
    exact ⟨J,B,τ,js,jc,jg,⟨i,out,bid⟩,guard.source pose.home src (pose.left sp),
      step.better.rise,new,a.prior pose stock pc jg⟩
  obtain ⟨_,_,lo⟩ := a.bare_new pose stock src zc old step pc jg k path
  have zp := (atom_le a.state.nn k (show z ∈ ({z,x} : Finset G) by simp)).trans
    (lo.le.trans high)
  obtain ⟨y,_,qstock⟩ := a.choose_stock parts pc.ge sub qc
  exact (a.prepad pose qstock src zc old pg paid path high zp
    (fun r hr => (pay k r hr).trans high)).elim

end Setup
#print axioms Setup.high_request
end EFXNPlusFive.CommonReach
