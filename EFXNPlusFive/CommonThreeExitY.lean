import EFXNPlusFive.CommonThreeExitZ
import EFXNPlusFive.CommonThreeExitLow
import EFXNPlusFive.CommonRivalFinale

/-! [1843] §2. Testing the whole enlarged ticket at t, with an exterior search only when needed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem Switch.y_y_exit (turn : R0.Switch V ρ l) (prot : R0.Protection) (start : Starting v O t m a u d s)
    (run : Chosen v O d (InsideY v O t m) (fun D => D = {a,u}) {a,u} π)
    (paid_p : value v p {a,u} ≤ v p s) (ar : π r = d)
    (guard : ∀ i, OffThree p t m i → value v i {a,u} ≤ value v i (switched V π d {a,u} i))
    (hzguard : ∀ i, OffThree p t m i → value v i {h,z} ≤ value v i (switched V π d {a,u} i))
    (path : Walk (OnSide (OffThree p t m) (Arc v (switched V π d {a,u}))) r n)
    (bid : value v n (switched V π d {a,u} n) < value v n {h,y}) : False := by
  have sub : ({a,u} : Finset G) ⊆ C :=
    insert_subset (R0.pc R0.ap) (singleton_subset_iff.mpr R0.uc)
  have bill (i : I) {cost : ℝ} (ac : value v i {a,u} ≤ cost)
      (zc : value v i {h,z} ≤ cost) : Heads v i {z,a,u} cost :=
    old_pad R0.trial.nn (card_pair R0.cu) ac
      (fun e he => R0.highest.best i e (sub he)) (R0.hz_ne R0.zt) zc
  have bills (i) (oi : OffThree p t m i) := bill i (guard i oi) (hzguard i oi)
  have mn : Heads v m {z,a,u} (v m w) := by
    refine bill m ?_ (R0.dear (.inr rfl)).le
    apply le_trans _ (prot.he b (mem_insert_of_mem R0.bp))
    apply mono_value R0.trial.nn m
    rw [R0.pp]
    simp [insert_subset_iff,R0.ab,(R0.distinct_pu R0.bp).symm]
  have base := Switch.positive_board R0 turn start run.toMount
  rw [show ({z,y} : Finset G) = {y,z} from pair_comm z y] at base
  obtain ⟨W',rack,up,same'⟩ := Switch.y_award R0 turn start run ar path bid base
    (fun _ _ => rfl) R0.yt (R0.hz_ne R0.zt) R0.zy.symm
  have layout := Switch.central_parts R0 turn start (R0.tc R0.zt)
  have out (i) (oi : OffThree p t m i) := Heads.raise (bills i oi) (up i)
  by_cases bt : Pays v (fun n => v n h) {b,x,g} t (value v t {z,a,u})
  · exact R0.award_t rack layout (R0.j_pay_p prot start) R0.j_pay_m bt
      (bill p paid_p (R0.private_prices prot start).2.2.1.le) mn out
  have small : value v t {z,a,u} ≤ v t s :=
    le_of_not_ge (fun ge => bt ((R0.j_pay_at t).mono (start.gains.le.trans ge)))
  by_cases budget : v p h ≤ max (value v p {z,a,u}) (value v p {b,x,g})
  · have same (i) (ix : InX v O p t i) : W' i = V i := by
      have id' : i ≠ d := fun eq => ix.2 (eq ▸ start.path.1.1)
      rw [same' i ix]
      simp [switched,run.fixed i (fun y => ix.2 y.1),id']
    refine Switch.terminal R0 turn rack same layout.reverse (.inr (.inl ⟨s,rfl⟩)) ?_ ?_ mn out
      (insert_subset (R0.tc R0.zt) sub) (.inl ?_) budget
    · simpa only [value,sum_singleton] using start.gains.le
    · rw [value,sum_singleton];exact heads_of_ge R0.trial.nn small
    simp [subset_iff]
  exact Switch.low_both R0 turn start run ar mn bills small budget

end Rivals
#print axioms Rivals.Switch.y_y_exit
end EFXNPlusFive.CommonTopMenu
