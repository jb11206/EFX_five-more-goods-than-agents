import EFXNPlusFive.CommonThreeRoute
import EFXNPlusFive.CommonThreeLead
import EFXNPlusFive.CommonRivalCompare
import EFXNPlusFive.CommonRivalReady

/-! In the expensive-p alternative every true high demand in the
unmodified Y state must be supplied by the actual crossed ticket.
The first orientation can then be compared with all four heads paid. -/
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

theorem Switch.active_x (turn : R0.Switch V ρ l) : InX v O p t l := by
  constructor
  · intro lp
    have hit := turn.slot
    rw [lp,turn.pin] at hit
    exact R0.active hit
  intro tl
  have hold := turn.pose.frozen l tl
  have lp := hold.symm.trans turn.slot
  exact R0.outside (lp ▸ tl)

theorem Switch.active_off (turn : R0.Switch V ρ l) : OffThree p t m l := by
  have lx := Switch.active_x R0 turn
  exact ⟨⟨lx.1,fun h' => lx.2 (h'.symm ▸ R0.inside)⟩,
    fun h' => lx.2 (h'.symm ▸ (.refl : Home v O t t))⟩

theorem Switch.high_source (turn : R0.Switch V ρ l) (prot : R0.Protection)
    (start : Starting v O t m a u d s)
    (best : ∀ d' f', Starting v O t m a u d' f' → v p f' ≤ v p s)
    (high : v p s < value v p {a,u})
    (on' : OffThree p t m n) (eq : ({z,y} : Finset G) = {f,e})
    (bid : value v n (V n) ≤ value v n {h,f}) :
    (∀ i, OffThree p t m i → value v i {b,x,g} ≤ value v i (V i)) ∧
      Walk (OnSide (OffThree p t m) (Arc v V)) l n := by
  have clear := Switch.original_clear R0 turn
  obtain ⟨r,src,path⟩ := source_path clear n
  have ox := OnSide.backward path on'
  have charge (i) (oi : OffThree p t m i) : value v i (V r) ≤ value v i (V i) :=
    le_of_not_gt fun yes => src i ⟨oi,ox,yes⟩
  have stage := Switch.z_stage R0 turn
  rcases stage.shape r ox.1 ox.2 with act|⟨α,bare⟩
  · have ol := Switch.active_off R0 turn
    have same := stage.uniq r l ox.1 ol.1 ox.2 ol.2 b (by rw [act];simp)
      (by rw [turn.pose.left turn.slot];simp)
    exact ⟨fun i oi => by rw [←act];exact charge i oi,by rwa [←same]⟩
  have qs (i) (oi : OffThree p t m i) : v i α ≤ value v i (V i) := by
    simpa only [bare,value,sum_singleton] using charge i oi
  by_cases lead : Leads v O t m a u r
  · obtain ⟨π,fp,fm,ft,gain⟩ := three_route clear ox path bid
    exact (Switch.lead_bare R0 turn prot start best high lead bare qs eq π fp fm ft gain).elim
  exact (Switch.exterior_supply R0 turn prot start ox bare qs lead path eq bid).elim

theorem Switch.compare_z (turn : R0.Switch V ρ l) (prot : R0.Protection)
    (start : Starting v O t m a u d s)
    (rack : ThreeRack v h {b,x,g} p t m U W)
    (up : ∀ i, OffThree p t m i → value v i (V i) ≤ value v i (W i))
    (clear : Clear (OnSide (OffThree p t m) (Arc v W)))
    (same : W l = V l)
    (pay : ∀ i, OffThree p t m i → value v i {b,x,g} ≤ value v i (W i))
    (path : Walk (OnSide (OffThree p t m) (Arc v W)) l n)
    (bid : value v n (W n) ≤ value v n {h,z})
    (part : Parts U P {w} {h,z,y})
    (rp : Regular v (fun i => v i h) {b,x,g} P)
    (sp : v p s ≤ value v p P) : False := by
  have ol := Switch.active_off R0 turn
  obtain ⟨π,fp,fm,ft,gain⟩ := three_route clear ol path bid
  have pp := (R0.q_pay_p prot start).mono sp
  have mm : Pays v (fun i => v i h) (insert y {b,x,g}) m (value v m {w}) := by
    rw [value,sum_singleton];exact R0.q_pay_m
  have heads := R0.q_heads R0.all_X_K (fun i oi => (turn.rise i).trans (up _ oi)) pay
  exact R0.trial.no (rack.compare R0.trial.nn ol (same.trans (turn.pose.left turn.slot))
    ⟨b,by simp⟩ part (R0.hz_ne R0.yt) R0.zy (fun i => R0.highest.best i _ (R0.tc R0.zt)) rp
    (.inr (.inl ⟨w,rfl⟩)) pp mm heads π fp fm ft gain)

end Rivals
end EFXNPlusFive.CommonTopMenu
