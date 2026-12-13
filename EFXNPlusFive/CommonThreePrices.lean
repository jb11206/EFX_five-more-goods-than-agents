import EFXNPlusFive.CommonThreeZ
import EFXNPlusFive.CommonDepositPrices
import EFXNPlusFive.CommonRivalSponsor

/-! Exact central reserves and the head payments used by either
positive-start alternative. -/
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

theorem mixed_parts : Parts ({w,a,u,h,z,y} : Finset G) {a,u} {w} {h,z,y} := by
  have st := R0.j_stock
  have wx : w ∉ ({z,h,y} : Finset G) := fun yes => R0.wc ((st.cover _).mpr (.inr (.inr yes)))
  refine ⟨?_,?_,?_,?_⟩
  · intro r;simp only [mem_insert,mem_singleton];tauto
  · intro r hr hw
    exact R0.wc ((st.cover _).mpr (.inr (.inl (mem_singleton.mp hw ▸ hr))))
  · intro r hr;rw [insert_comm h z];exact st.th _ hr
  intro r hr;rw [mem_singleton.mp hr,insert_comm h z];exact wx

theorem Switch.s_parts (turn : R0.Switch V ρ l) (start : Starting v O t m a u d s) :
    Parts ({s,w,h,z,y} : Finset G) {s} {w} {h,z,y} := by
  have od := R0.y_off start.path.1
  have off := (Switch.z_rack R0 turn).free d od.1 od.2 s
    (by rw [turn.pose.home d start.path.1.1,start.held];simp)
  refine ⟨?_,?_,?_,R0.mixed_parts.th⟩
  · intro r;simp only [mem_insert,mem_singleton]
  · intro r hr hw;apply off;rw [←mem_singleton.mp hr,mem_singleton.mp hw];simp
  intro r hr yes
  rw [mem_singleton.mp hr] at yes
  exact off (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem yes)))

theorem j_pay_at (r : I) : Pays v (fun i => v i h) {b,x,g} r (value v r (O r)) :=
  ⟨R0.setup.cap r,R0.j_old r⟩

theorem j_pay_p (prot : R0.Protection) (start : Starting v O t m a u d s) :
    Pays v (fun i => v i h) {b,x,g} p (v p s) :=
  (R0.j_pay_at p).mono (R0.floor.trans (R0.private_prices prot start).2.1.le)

theorem j_pay_m : Pays v (fun i => v i h) {b,x,g} m (v m w) :=
  ⟨R0.mh,heads_of_ge R0.trial.nn ((R0.j_price (.inl R0.inside)).trans (R0.dear (.inl rfl)).le)⟩

theorem j_pay_t : Pays v (fun i => v i h) {b,x,g} t (value v t {h,z}) := by
  have cap : value v t (O t) ≤ value v t {h,z} := by
    have cheap := (R0.low R0.zt R0.pose (.refl : Home v O t t)).1.le
    have tail := (mono_value R0.trial.nn t (subset_insert g ((O t).erase z))).trans cheap
    rw [pair_price v t (R0.hz_ne R0.zt),add_comm]
    have cost : value v t (O t) = v t z + value v t ((O t).erase z) := by
      simpa only [value,insert_erase R0.zt] using (sum_insert (notMem_erase z (O t)) (f := v t))
    rw [cost];exact add_le_add le_rfl tail
  exact (R0.j_pay_at t).mono cap

end Rivals
end EFXNPlusFive.CommonTopMenu
