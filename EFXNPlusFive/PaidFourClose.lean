import EFXNPlusFive.SingleLow
import EFXNPlusFive.HighCycleClose
import EFXNPlusFive.ProtectedPaidFrontier
import EFXNPlusFive.FundedPerturbation

/-!
# Completion of any funded four-pair entrance

Both alternatives to the possible final cycle are discharged on its
actual labelled packets. The paid perturbation in the last theorem
preserves this very inventory while retaining every strict comparison
of the original prices. The resulting owner map therefore transfers
under the literal deletion test, including at zero-valued labels.
-/
namespace EFXNPlusFive
open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P : Finset I} {B : I → Finset G}

namespace Homogeneous
open Quartet ProtectedStop

theorem live_cycle_close [DecidableEq I] {h : G} {ρ : I}
    (live : LiveCycle v C h ρ)
    (nn : ∀ i g, 0 ≤ v i g) (hc : C.card = 9)
    (gen : ∀ i, Function.Injective (value v i)) :
    ∃ alloc : OwnerMap I G, IsEFX v alloc := by
  by_contra no
  obtain ⟨B,c,d,p,i,k,j,dck,o,pr,tri⟩ := live
  obtain ⟨ik,ij,kj⟩ := distinct_cycle dck o tri
  by_cases hi : Top v C i h
  · by_cases hk : Top v C k h
    · by_cases hj : Top v C j h
      · exact high_cycle_close dck o pr nn no hc gen tri ik ij kj hi hk hj
      exact low_cycle_close dck o pr nn no hc gen tri.rotate.rotate ij.symm kj.symm ik hj
    exact low_cycle_close dck o pr nn no hc gen tri.rotate kj ik.symm ij.symm hk
  exact low_cycle_close dck o pr nn no hc gen tri ik ij kj hi

end Homogeneous

namespace PaidFour

/-- Direct generic entrance. There is no hypothesis about the number of
tops, deficiency of an exterior matching, a reserve, or a selected route. -/
theorem complete_generic (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (gen : ∀ i, Function.Injective (value v i)) :
    ∃ alloc : OwnerMap I G, IsEFX v alloc := by
  classical
  rcases Homogeneous.paid_four_or_live_cycle s nn hex gen with done|⟨_,_,_,_,live⟩
  · exact done
  exact Homogeneous.live_cycle_close live nn (s.card_active hex) gen

/-- Arbitrary nonnegative additive valuations, with the actual physical
outside singletons and four disjoint active pairs. All prices may tie. -/
theorem complete (s : PaidFour v C P B) (nn : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5) :
    ∃ alloc : OwnerMap I G, IsEFX v alloc := by
  obtain ⟨w,pos,gen,keep,pay⟩ :=
    exists_positive_generic_preserving_paid v nn C B s.shape s.paid
  have strict : PaidFour w C P B :=
    ⟨s.four,s.pair,s.bare,s.outside,s.unique,fun i g hg => (pay i g hg).le⟩
  obtain ⟨alloc,efx⟩ := strict.complete_generic (fun i g => (pos i g).le) hex gen
  exact ⟨alloc,isEFX_transfer_of_strict_preservation v w alloc keep efx⟩

end PaidFour
#print axioms Homogeneous.live_cycle_close
#print axioms PaidFour.complete_generic
#print axioms PaidFour.complete
end EFXNPlusFive
