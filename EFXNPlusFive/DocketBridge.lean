import EFXNPlusFive.FreeDocket
import EFXNPlusFive.OneSideMenuGuard
import EFXNPlusFive.PositiveAssembly

namespace EFXNPlusFive
open Finset FreeHole

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C : Finset G} {h : G} {s : I}
    {P Q D : Finset I} {N W : I → Finset G} {f : I → G}

theorem OneSide.SideStart.docket (a : OneSide.SideStart v C f D h Q W s P N)
    (hv : ∀i g, 0 ≤ v i g) (generic : ∀i, Function.Injective (value v i)) (h8 : C.card=8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    HasDocket v C f W s P N := by
  obtain ⟨U,r,E,B,Z,e,p,q,t,d,x,y,b,l,m,α,X,w,R,z,k,sh⟩ := a.shifted hv h8 generic no no4
  exact ⟨U,r,E,B,Z,e,p,q,t,d,x,y,b,l,m,α,X,w,R,z,k,sh,a.choice,a.floor,
    a.menuGuard hv h8 generic no no4,a.quiet hv h8 no no4,a.quietU hv h8 no no4 sh.sub,hv,
    generic,h8,no,no4,a.rank.tops.mem,a.rank.tops.price⟩

namespace PositiveFrontier

/-- All noncommon entrances have the same physical terminal requirement. -/
def DocketTarget (I G : Type*) [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] :=
  ∀ {v : I → G → ℝ} {C : Finset G} {f : I → G} {W : I → Finset G}
    {s : I} {P : Finset I} {N : I → Finset G} {U : Finset G}
    {r : I} {E : Finset I} {B : I → Finset G} {Z : Finset I}
    {e p q t : I} {d x y b l m : G} {α : I} {X : Finset I} {w : I}
    {R : I → Finset G} {z k : G},
    Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k → False

/-- Neither of these terminal obligations is presumed here. -/
theorem of_joint_dischargers (common : CommonTarget I G)
    (shifted : DocketTarget I G) : ExactStatement I G := by
  apply of_dischargers common
  · intro v C c f A h P W t Q X start
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a⟩ :=
      start.docket c.nn c.generic c.eight c.no c.no4
    exact shifted a
  intro v C c f Q X s P A old _ start
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a⟩ :=
    start.docket old c.nn c.generic c.eight c.no c.no4
  exact shifted a

#print axioms OneSide.SideStart.docket
#print axioms of_joint_dischargers
end PositiveFrontier
end EFXNPlusFive
