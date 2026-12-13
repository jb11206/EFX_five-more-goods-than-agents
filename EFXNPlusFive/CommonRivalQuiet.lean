import EFXNPlusFive.CommonThreePrices

/-!
# Closing the positive start when the two remaining high pairs are paid

Place the three central bundles literally. The unseen deletion z+y is
covered by the original pair bank outside m and by the m purse at m.
-/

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

theorem quiet_finish (rack : ThreeRack v h {b,x,g} p t m {f,w,h,z,y} W)
    (start : Starting v O t m a u d f) (turn : R0.Switch V ρ l) (prot : R0.Protection)
    (hz : ∀ i, OffThree p t m i → value v i {h,z} ≤ value v i (W i))
    (hy : ∀ i, OffThree p t m i → value v i {h,y} ≤ value v i (W i))
    (old : ∀ i, OffThree p t m i → value v i (O i) ≤ value v i (W i)) : False := by
  obtain ⟨_,pb,pz,mf⟩ := R0.private_prices prot start
  have py := Switch.s_high R0 turn prot start mf.le pb.le
  have bank : Whole v O {z,y} := R0.f_pair R0.initial (by simp [R0.zt]) (by simp [R0.yt])
  have pay (r : I) {c : ℝ} (zy : value v r {z,y} ≤ c)
      (ash : value v r {h,z} ≤ c) (bsh : value v r {h,y} ≤ c) :
      Heads v r {h,z,y} c := by
    apply pad_heads R0.trial.nn (card_pair R0.zy) zy
    intro e he
    rw [pair_comm]
    rcases mem_insert.mp he with eq|eq
    · rw [eq];exact ash
    rw [mem_singleton.mp eq];exact bsh
  have bare (r : I) {H : Finset G} {e : G} : Heads v r {e} (value v r H) :=
    bare_heads (sum_nonneg fun _ _ => R0.trial.nn _ _)
  apply R0.trial.no
  refine rack.finish R0.trial.nn {f} {w} {h,z,y} (Switch.s_parts R0 turn start) ?_ ?_ ?_
    ⟨bare p,?_⟩ ⟨bare m,?_⟩ ⟨bare t,bare t⟩ ?_
  · rw [value,sum_singleton];exact R0.j_pay_p prot start
  · rw [value,sum_singleton];exact R0.j_pay_m
  · exact R0.j_pay_t.mono (mono_value R0.trial.nn t (by simp [insert_subset_iff]))
  · rw [value,sum_singleton]
    exact pay p ((bank p).trans (R0.floor.trans pb.le)) pz.le py.le
  · rw [value,sum_singleton]
    have sub : ({z,y} : Finset G) ⊆ insert g (O t) := by simp [insert_subset_iff,R0.zt,R0.yt]
    exact pay m ((mono_value R0.trial.nn m sub).trans R0.mquad)
      (R0.dear (.inr rfl)).le (Switch.m_high R0 turn).le
  intro r or' rt
  have off : OffThree p t m r := ⟨or',rt⟩
  exact ⟨bare r,bare r,pay r ((bank r).trans (old r off)) (hz r off) (hy r off)⟩

#print axioms quiet_finish
end Rivals
end EFXNPlusFive.CommonTopMenu
