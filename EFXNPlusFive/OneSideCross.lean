import EFXNPlusFive.OneSideMixedEnd
import EFXNPlusFive.OneSideReturn
import EFXNPlusFive.CrossFirm

/-!
# Actual unrestricted one-sided entrance to the crossed-terminal arguments

The result holds for all counts of two or more tops. In particular it
does not use the full-flexibility rank hypothesis, nor an assumed cap
optimality over shapes larger than 222.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops FreeHole MobileSide
open EFXNPlusFive.TwoFlexibleReduction (Blocked)
open EFXNPlusFive.Early (Initial322 core)

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C U Y : Finset G} {h : G} {s r i j e p q t : I}
    {P Q D E Z : Finset I} {N W B : I → Finset G} {f : I → G}

omit [DecidableEq I] in
theorem Crossing.rev (x : Crossing v C f W D Z Y U) :
    Crossing v C f W D Z U Y := by
  exact ⟨⟨x.proper,x.gap,x.right,x.left,x.apart.symm,
    fun i hi => (x.low i hi).symm,x.wantB,x.wantA⟩,x.miss,x.count,
    (union_comm U Y).trans x.partition,x.seats⟩

namespace SideStart
variable (a : SideStart v C f D h P W s Q N)
include a

/-- Both orientations of a secondary two-triple obstruction are ruled
out by just one weak pair witness and one support witness. -/
theorem no_block (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (b : Blocked v C f W Z Y U) (support : Support v C D Y ∨ Support v C D U)
    (pair : ∃ J, (J ⊆ Y ∨ J ⊆ U) ∧ J.card = 2 ∧ ∃ i, value v i (W i) ≤ value v i J) :
    False := by
  have x := a.rank.cross hv h8 b support
  obtain ⟨J,hj,h2,hi⟩ := pair
  rcases hj with hj | hj
  · exact x.no_release a.rank a.old a.other hv generic h8 no no4 ⟨J,hj,h2,hi⟩
  · exact x.rev.no_release a.rank a.old a.other hv generic h8 no no4 ⟨J,hj,h2,hi⟩

theorem terminal_of_ready (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (b : Ready v C s N U r E B) : ∃ Z, Terminal v C s N U r E B Z := by
  rcases a.split hv h8 generic no b with hz | ⟨Z,_,x⟩
  · exact hz
  obtain ⟨J,hJ,h2,⟨i,hi,hp⟩,_⟩ := b.release
  exact (x.no_release a.rank a.old a.other hv generic h8 no no4
    ⟨J,hJ,h2,i,(a.choice.floor _ hi).trans hp⟩).elim

theorem cross (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X) :
    ∃ U r E B Z e, Cross v C s N U r E B Z e ∧ Firm v C s N U B := by
  obtain ⟨i,hi,g,hg,hlt⟩ := a.wanted
  have h3 : ((N s).erase g).card = 3 := by rw [card_erase_of_mem hg,a.choice.quartet.1]
  obtain ⟨r,E,B,b,firm⟩ := a.choice.best hv (a.quiet hv h8 no no4)
    (a.quietU hv h8 no no4 (erase_subset g (N s))) a.floor (erase_subset _ _) h3 ⟨i,hi,hlt⟩
  obtain ⟨Z,z⟩ := a.terminal_of_ready hv h8 generic no no4 b
  obtain ⟨e,he,ho⟩ := a.escape z hv no
  exact ⟨_,r,E,B,Z,e,⟨z,he,ho⟩,firm⟩

theorem frame (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X) :
    ∃ U r E B Z e p q t, Frame v C s Q N U r E B Z e p q t ∧ Firm v C s N U B := by
  obtain ⟨U,r,E,B,Z,e,x,firm⟩ := a.cross hv h8 generic no no4
  obtain ⟨p,q,t,b⟩ := x.frame hv a.floor a.choice.toInventory generic a.choice.clear
    (x.whole hv generic a.rank.tops.mem a.rank.tops.price x.side.hole) no
  exact ⟨_,_,_,_,_,_,_,_,_,b,firm⟩

/-- Every descendant of either original active row remains inside D
even if a path is only known to pay the pure floor, not the N price. -/
theorem stays (hi : i ∈ D) (hj : j ≠ s)
    (hp : ∀ g ∈ C, v i g ≤ value v i (N j)) : j ∈ D := by
  by_cases hq : j ∈ Q
  · exact a.inside.1 hq
  obtain ⟨g,hgc,hg⟩ := a.choice.bare j hj hq
  have hN : g ∈ D.biUnion (eligible v C) :=
    mem_biUnion.mpr ⟨i,hi,mem_eligible.mpr ⟨hgc,by simpa [hg,value] using hp⟩⟩
  rw [← a.inside.2] at hN
  obtain ⟨k,hk,hkg⟩ := mem_biUnion.mp hN
  exact (a.choice.unique _ _ _ hkg (show g ∈ N j by rw [hg]; exact mem_singleton_self _)) ▸
    (mem_sdiff.mp hk).1

theorem descendants (hi : i ∈ D) (path : Quartet.Walk (edge v s N) i j) : j ∈ D := by
  induction path with
  | refl => exact hi
  | tail _ e ih => exact a.stays ih e.2.1 (fun _ hg => (a.floor _ e.1 _ hg).trans e.2.2.le)

theorem outside_in (generic : ∀ i, Function.Injective (value v i))
    (b : Frame v C s Q N U r E B Z e p q t) (hi : i ∉ Z) : i ∈ D :=
  a.descendants (a.inside.1 b.other) (b.dominates a.choice.toInventory generic hi)

theorem opposite (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X) :
    ∃ U r E B Z e p q t d x y b l m α,
      Opposite v C s Q N U r E B Z e p q t d x y b l m α ∧ Firm v C s N U B := by
  obtain ⟨U,r,E,B,Z,e,p,q,t,x,firm⟩ := a.frame hv h8 generic no no4
  obtain ⟨d,u,y,b,L,w⟩ := x.arms a.choice.toInventory hv a.floor
  have hu := x.whole hv generic a.rank.tops.mem a.rank.tops.price x.side.hole
  obtain ⟨l,m,α,_,op⟩ := w.opposite a.choice h8 hv generic a.floor hu no
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,op,firm⟩
end SideStart

#print axioms SideStart.no_block
#print axioms SideStart.terminal_of_ready
#print axioms SideStart.frame
#print axioms SideStart.outside_in
#print axioms SideStart.opposite
end EFXNPlusFive.OneSide
