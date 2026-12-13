import EFXNPlusFive.OneSideMenu
import EFXNPlusFive.CrossCharge

/-!
# The alternate two-pair press at the original vacancy

In particular this covers the late Y switch when both other active
packets lie in the original quartet. It does not require the new Y
to be a subset of that quartet, or its buyer to be the original one.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops FreeHole MobileSide VacantMenu

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C U : Finset G} {h k : G} {s r : I}
    {P Q D E : Finset I} {N W A : I → Finset G} {f : I → G}

namespace SideStart
variable (a : SideStart v C f D h P W s Q N)
include a

theorem charge (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X) :
    ∃ U r E B Z e p q t d x y b l m α,
      Charged v C s Q N U r E B Z e p q t d x y b l m α := by
  obtain ⟨U,r,E,B,Z,e,x,firm⟩ := a.cross hv h8 generic no no4
  exact ⟨_,_,_,_,_,_,x.charge a.choice h8 hv generic a.floor
    (x.whole hv generic a.rank.tops.mem a.rank.tops.price x.side.hole)
    (a.quietU hv h8 no no4 x.sub) no firm⟩

theorem pair_press (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (x : Mobile v C k s E A) (hr : r ∈ E) (h3 : (A r).card = 3)
    (pairs : ∀ i ∈ E, i ≠ r → (A i).card = 2)
    (core : ∀ i ∈ E, i ≠ r → A i ⊆ N s) : False := by
  obtain ⟨b,hb,hq,hh,hx⟩ := a.low
  obtain ⟨j,hj,hjr,hs⟩ := original_support x a.rank.cut a.outside r
  have hlt : ({r,j} : Finset I).card < E.card := by
    rw [card_pair hjr.symm,x.three]; decide
  obtain ⟨q,he,hq'⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert,mem_singleton,not_or] at hq'
  have hdis : Disjoint (N b) (A q) := disjoint_left.mpr fun {_} hi hg => a.choice.hole
    ((a.choice.unique b s _ hi (core q he hq'.1 hg)) ▸ hq)
  exact triple_exit x a.rank a.old.paid.eligible_union a.other hv h8 no no4 hr h3 pairs
    ⟨j,hj,hjr,hs,q,he,hq'.2,hdis⟩ hb hx hh

end SideStart
#print axioms SideStart.charge
#print axioms SideStart.pair_press
end EFXNPlusFive.OneSide
