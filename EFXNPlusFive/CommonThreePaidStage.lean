import EFXNPlusFive.CommonThreeSupply
import EFXNPlusFive.CommonThreeSource
import EFXNPlusFive.CommonRivalDouble

/-!
# Positive starts force a source at the chosen inside pair

On the same cleared mount, exclude bare and crossed-ticket suppliers
for both high pairs before using the all-heads terminal. A request
for the second high pair is used only with the first already paid.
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

theorem CrossReady.paid_stage (ready : R0.CrossReady V ρ d r l L)
    (prot : R0.Protection) (start : Starting v O t m a u o s)
    (run : Chosen v O o (InsideY v O t m) (fun D => D = {a,u}) {a,u} π)
    (post : W = switched V π o {a,u}) :
    ∃ j', π j' = o ∧ (∀ i, OffThree p t m i → value v i {a,u} ≤ value v i (W i)) ∧
      ((∃ n, Walk (OnSide (OffThree p t m) (Arc v W)) j' n ∧
        value v n (W n) < value v n {h,z}) ∨
      ((∀ n, OffThree p t m n → value v n {h,z} ≤ value v n (W n)) ∧
        ∃ n, Walk (OnSide (OffThree p t m) (Arc v W)) j' n ∧
          value v n (W n) < value v n {h,y})) := by
  classical
  have turn := ready.turn
  have rack : ThreeRack v h {b,x,g} p t m {s,w,h,z,y} W := by
    rw [post];exact Switch.positive_board R0 turn start run.toMount
  have up (k) (_ : OffThree p t m k) : value v k (V k) ≤ value v k (W k) := by
    rw [post];exact y_gain turn.pose.home start.path.1 run.toMount k
  have keep (k) (ok : OffThree p t m k) := (turn.pose.rise k).trans (up k ok)
  have same (k) (xk : InX v O p t k) : W k = V k := by
    rw [post];exact R0.run_fixed start run.toMount (fun yes => xk.2 yes.1.1)
  have clear : Clear (OnSide (OffThree p t m) (Arc v W)) := by
    apply Switch.clear_Z R0 turn same keep
    rw [post];exact Starting.clear_y turn.pose.home run
  have part := Switch.s_parts R0 turn start
  have regular : Regular v (fun i => v i h) {b,x,g} {s} := .inr (.inl ⟨s,rfl⟩)
  by_cases hz : ∀ n, OffThree p t m n → value v n {h,z} ≤ value v n (W n)
  · by_cases hy : ∀ n, OffThree p t m n → value v n {h,y} ≤ value v n (W n)
    · exact (R0.quiet_finish rack start turn prot hz hy keep).elim
    push Not at hy
    obtain ⟨n,off,ask⟩ := hy
    rcases Switch.paid_supply R0 turn prot start run post clear off (pair_comm z y) ask with
      ⟨_,path⟩|⟨j',ar,bill,path⟩
    · exact (CrossReady.f_end R0 ready rack same keep clear path ask.le part regular
        (by simpa only [value,sum_singleton] using start.gains.le)).elim
    exact ⟨j',ar,bill,.inr ⟨hz,n,path,ask⟩⟩
  push Not at hz
  obtain ⟨n,off,ask⟩ := hz
  rcases Switch.paid_supply R0 turn prot start run post clear off rfl ask with
    ⟨bill,path⟩|⟨j',ar,bill,path⟩
  · exact (Switch.compare_z R0 turn prot start rack up clear (same d (Switch.d_in R0 turn))
      bill path ask.le part regular (by simp [value])).elim
  exact ⟨j',ar,bill,.inl ⟨n,path,ask⟩⟩

#print axioms CrossReady.paid_stage
end Rivals
end EFXNPlusFive.CommonTopMenu
