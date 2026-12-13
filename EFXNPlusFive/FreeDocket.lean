import EFXNPlusFive.FreeMenuGuard

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu
open EFXNPlusFive.Quartet (Walk Clear)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C U : Finset G} {f : I → G} {W N B R : I → Finset G}
    {s r e p q t α w : I} {P E Z X : Finset I} {d x y b l m z k : G}

/-- Shared input for the old-inventory cuts and exterior menus. The
old W-scale, the actual N maximiser, and the same labelled shifted
configuration are kept together. There is no assumption that the
chosen marks are distinct. -/
structure Docket (v : I → G → ℝ) (C : Finset G) (f : I → G) (W : I → Finset G)
    (s : I) (P : Finset I) (N : I → Finset G) (U : Finset G)
    (r : I) (E : Finset I) (B : I → Finset G) (Z : Finset I)
    (e p q t : I) (d x y b l m : G) (α : I) (X : Finset I) (w : I)
    (R : I → Finset G) (z k : G) : Prop
    extends Shifted v C s P N U r E B Z e p q t d x y b l m α X w R z k where
  choice : Chosen v C W s P N
  floor : Floor v C s N
  menu : MenuGuard v C s P N
  quiet : QuietFor v C s none
  quietU : QuietFor v C s (some U)
  hv : ∀ i g, 0 ≤ v i g
  generic : ∀ i, Function.Injective (value v i)
  h8 : C.card = 8
  no : ¬∃ a : OwnerMap I G, IsEFX v a
  no4 : ¬∃ D P' X, PaidFour v D P' X
  mark : ∀ i, f i ∈ C
  top : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i)

namespace Docket
variable (a : Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k)
include a

theorem optional : OptionalGuard v C s N q := a.menu.optional q a.other

theorem allowPress {k' E' A r'} (mob : Mobile v C k' s E' A) (hr : r' ∈ E') (h3 : (A r').card = 3)
    (pairs : ∀ i ∈ E', i ≠ r' → (A i).card = 2)
    (core : ∀ i ∈ E', i ≠ r' → A i ⊆ N s) : False :=
  a.menu.press mob hr h3 pairs core

theorem clear : Clear (edge v s N) := a.choice.clear
theorem hu : Covers v C U s U := a.whole a.hv a.generic a.mark a.top a.side.hole

end Docket

/-- Every physical witness required by Docket; none of the structural
labels below are free choices by a later terminal argument. -/
def HasDocket (v : I → G → ℝ) (C : Finset G) (f : I → G) (W : I → Finset G)
    (s : I) (P : Finset I) (N : I → Finset G) :=
  ∃ U r E B Z e p q t d x y b l m α X w R z k,
    Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k

theorem Start.docket {Q : Finset I} (a : Start v C f W s P N)
    (old : PaidThree v C Q W) (hv : ∀ i g, 0 ≤ v i g)
    (generic : ∀ i, Function.Injective (value v i)) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    HasDocket v C f W s P N := by
  obtain ⟨U,r,E,B,Z,e,p,q,t,d,x,y,b,l,m,α,X,w,R,z,k,sh⟩ := a.shifted old hv generic h8 no no4
  have quiet : Quiet v C s := quiet_of_rank old a.rank hv h8 no no4
  exact ⟨U,r,E,B,Z,e,p,q,t,d,x,y,b,l,m,α,X,w,R,z,k,sh,a.choice,a.floor,
    a.menuGuard old hv h8 no no4,quiet.localise none,quiet.localise _,hv,generic,h8,
    no,no4,a.rank.mark,a.rank.top⟩

#print axioms Start.docket
#print axioms Docket.hu
end EFXNPlusFive.FreeHole
