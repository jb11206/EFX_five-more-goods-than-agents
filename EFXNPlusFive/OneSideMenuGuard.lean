import EFXNPlusFive.OneSideShift
import EFXNPlusFive.FreeMenuGuard

/-! The same menu guards with no full-rank assumption. -/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour FreeHole

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C : Finset G} {h : G} {s : I}
    {P Q D : Finset I} {N W : I → Finset G} {f : I → G}

theorem SideStart.menuGuard (a : SideStart v C f D h P W s Q N)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X) :
    MenuGuard v C s Q N := by
  have stay (i : I) (hi : FromPair v s Q N i) : i ∈ D := by
    obtain ⟨q,hq,path⟩ := hi
    exact a.descendants (a.inside.1 hq) path
  constructor
  · exact fun _ hq => a.guard hv h8 no no4 hq
  · exact fun mob hi h3 pair core => a.pair_press hv h8 no no4 mob hi h3 pair core
  · rintro t E A b paid ⟨i,hp,hi⟩
    exact no (a.rank.menu hv b paid ⟨i,stay _ hp,hi⟩)
  · rintro t r E A b paid old wh ⟨J,hJ,h2,i,hi,hrise⟩ ⟨j,hj,hgt⟩
    exact a.no_switch hv h8 generic no no4 b paid old
      (Or.inr ⟨r,stay _ wh,(paid r b.distinct.symm).1⟩)
      ⟨J,hJ,h2,i,(a.choice.floor _ hi).trans hrise.le⟩
      ⟨j,(a.choice.floor _ hj).trans hgt.le⟩

#print axioms SideStart.menuGuard
end EFXNPlusFive.OneSide
