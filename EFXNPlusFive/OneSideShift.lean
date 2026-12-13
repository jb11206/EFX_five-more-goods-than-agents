import EFXNPlusFive.OneSideCharge
import EFXNPlusFive.CrossFirst

/-! The one-sided starting selector reaches the same physical first
exterior shift as the fully flexible route. Only the actual receiver
of the replacement triple needs a one-sided support witness. -/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops FreeHole

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C U : Finset G} {h k : G} {s r q : I}
    {P Q D E : Finset I} {N W A : I → Finset G} {f : I → G}

namespace SideStart
variable (a : SideStart v C f D h P W s Q N)
include a

theorem guard (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (hq : q ∈ Q) : OptionalGuard v C s N q := by
  intro k t E A i mob hi h3 pair sw path
  exact a.optional_of_descendant hv h8 no no4 mob hi h3 pair sw hq path

theorem shifted (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X) :
    ∃ U r E B Z e p q t d x y b l m α X w R z k,
      Shifted v C s Q N U r E B Z e p q t d x y b l m α X w R z k := by
  obtain ⟨U,r,E,B,Z,e,p,q,t,d,x,y,b,l,m,α,c⟩ := a.charge hv h8 generic no no4
  have hu := c.whole hv generic a.rank.tops.mem a.rank.tops.price c.side.hole
  obtain ⟨X,w,corr⟩ := c.corridor a.choice.toInventory a.floor hv generic a.choice.clear hu no
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    corr.shifted a.choice.toInventory generic a.choice.clear hv a.floor a.rank.tops.mem
      a.rank.tops.price hu no (a.guard hv h8 no no4 c.other)⟩

end SideStart

#print axioms SideStart.shifted
end EFXNPlusFive.OneSide
