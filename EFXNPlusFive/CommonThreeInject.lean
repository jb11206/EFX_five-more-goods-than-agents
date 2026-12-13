import EFXNPlusFive.CommonThreeBills
import EFXNPlusFive.CommonDepositChoice

/-! An actual optimal Y remount is supported entirely among
predecessors of the strict Y claim. Paths leaving an exterior
source can therefore be preserved without replaying a changed slot. -/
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

theorem run_fixed (start : Starting v O t m a u d s)
    (run : Mount v O d (InsideY v O t m) (fun D => D = {a,u}) {a,u} π)
    (out : ¬ Leads v O t m a u n) : switched V π d {a,u} n = V n := by
  classical
  have nd : n ≠ d := fun eq => out (eq.symm ▸ start.path)
  suffices stay : π n = n by simp [switched,stay,nd]
  by_contra moving
  let L := univ.filter (fun r => π r ≠ r ∧ ¬ Leads v O t m a u r)
  have mem (r : I) : r ∈ L ↔ π r ≠ r ∧ ¬ Leads v O t m a u r := by simp [L]
  have step (r : I) (hr : r ∈ L) : YArrow v O t m r (π r) := by
    obtain ⟨move,out'⟩ := (mem r).mp hr
    have yr : InsideY v O t m r := by_contra fun no => move (run.fixed r no)
    have off : π r ≠ d := fun eq => out' ⟨yr,r,yr,.refl,run.buyer eq⟩
    exact ⟨yr,run.stays r yr,run.strict r move off⟩
  have closed : L.map π.toEmbedding ⊆ L := by
    intro i li
    obtain ⟨r,hr,rfl⟩ := mem_map.mp li
    have edge := step r hr
    obtain ⟨move,miss⟩ := (mem r).mp hr
    refine (mem _).mpr ⟨fun eq => move (π.injective eq),?_⟩
    rintro ⟨_,k,yk,path,want⟩
    exact miss ⟨edge.1,k,yk,path.head edge,want⟩
  have same := eq_of_subset_of_card_le closed (by simp)
  obtain ⟨i,li,src⟩ := R0.trial.clear L ⟨n,(mem _).mpr ⟨moving,out⟩⟩
  obtain ⟨r,hr,rpi⟩ := mem_map.mp (show i ∈ L.map π.toEmbedding by rwa [same])
  apply src r hr
  rw [←rpi]
  exact (step r hr).2.2

theorem Switch.transfer (turn : R0.Switch V ρ l) (prot : R0.Protection)
    (same : ∀ i, ¬ Leads v O t m a u i → W i = V i)
    (out : ¬ Leads v O t m a u r)
    (path : Walk (OnSide (OffThree p t m) (Arc v V)) r n) :
    (¬ Leads v O t m a u n) ∧ Walk (OnSide (OffThree p t m) (Arc v W)) r n := by
  induction path with
  | refl => exact ⟨out,.refl⟩
  | @tail i j _ e' ih =>
    have miss := fun yes => ih.1 (Switch.leads_prev R0 turn prot e' yes)
    refine ⟨miss,ih.2.tail ⟨e'.1,e'.2.1,?_⟩⟩
    rw [Arc,same i ih.1,same j miss];exact e'.2.2

theorem Switch.inject_Y (turn : R0.Switch V ρ l) (start : Starting v O t m a u d s) :
    ∃ W, ThreeRack v h {b,x,g} p t m {s,w,h,z,y} W ∧ Rise v V W ∧
      (∀ i, ¬ Leads v O t m a u i → W i = V i) ∧
      (∀ i, InX v O p t i → W i = V i) ∧
      Clear (OnSide (OffThree p t m) (Arc v W)) := by
  obtain ⟨π,run⟩ := start.chosen R0.trial
  let W := switched V π d {a,u}
  have up : Rise v V W := y_gain turn.pose.home start.path.1 run.toMount
  have same (r) (nr : ¬ Leads v O t m a u r) : W r = V r := R0.run_fixed start run.toMount nr
  have ext (r) (xr : InX v O p t r) : W r = V r := same r (fun yes => xr.2 yes.1.1)
  refine ⟨W,Switch.positive_board R0 turn start run.toMount,up,same,ext,?_⟩
  exact Switch.clear_Z R0 turn ext (fun i _ => (turn.pose.rise i).trans (up i))
    (Starting.clear_y turn.pose.home run)

theorem Switch.s_guard (turn : R0.Switch V ρ l) (prot : R0.Protection)
    (start : Starting v O t m a u d s) (n : I) (on' : OffThree p t m n) :
    v n s ≤ value v n (V n) := by
  by_cases tn : Home v O t n
  · exact (start.privateR n tn on'.2).trans (turn.pose.rise n)
  have offer := prot.labels n ⟨on'.1.1,tn⟩ d start.path
  rw [start.held,value,sum_singleton] at offer
  exact offer.trans (turn.rise n)

end Rivals
end EFXNPlusFive.CommonTopMenu
