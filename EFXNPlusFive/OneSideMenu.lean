import EFXNPlusFive.OneSideCross
import EFXNPlusFive.FreeOptional

/-!
# Changing the actual vacancy in a one-sided menu

These tests require no global matching assumption at the later vacancy.
The relevant exposed packet has an active-floor witness in D. Neither
the identity of that witness nor a preceding seat in a different
matching is used as a replacement for a real common-bill placement.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops FreeHole MobileSide VacantMenu

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C U J L : Finset G} {h k : G} {s r t i : I}
    {P Q D E : Finset I} {N W A : I → Finset G} {f : I → G}

omit [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G] in
theorem MobileSide.Support.mono (a : Support v C D J)
    (hv : ∀ i g, 0 ≤ v i g) (h : J ⊆ U) : Support v C D U := by
  obtain ⟨i,hi,hp⟩ := a
  exact ⟨i,hi,fun _ hg => (hp _ hg).trans (value_mono_of_nonnegative _ hv i h)⟩

theorem SideRank.optional (d : SideRank v C D f h)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (a : Mobile v C k t E A) (hr : r ∈ E) (h3 : (A r).card = 3)
    (pair : ∀ i ∈ E, i ≠ r → (A i).card = 2)
    (old : Switch v C t r A) (support : Support v C D (A r)) : False := by
  obtain ⟨h7,Z,ht,ho,low⟩ :=
    a.optional_low hv h8 d.tops.mem d.tops.price no no4 hr h3 pair old
  apply MobileSide.repack a d _ hv h8 h7.le ht low no no4
  intro hsub
  obtain ⟨j,hj,hp⟩ := support
  exact (low.reject j (hsub hj) r ho).not_ge (hp _ (d.tops.mem _))

theorem SideRank.menu (d : SideRank v C D f h)
    (hv : ∀ i g, 0 ≤ v i g) (a : Inventory C t E A)
    (bill : ∀ i, i ≠ t → Covers v C (A t) i (A i)) (support : Support v C D (A t)) :
    ∃ m : OwnerMap I G, IsEFX v m := by
  obtain ⟨j,hj,hp⟩ := support
  exact d.complete a hv ⟨j,hp⟩ bill (Or.inr ⟨j,hj,hp⟩)

omit [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Cap222.strict3 (w : Cap222 v C L P W)
    (generic : ∀ i, Function.Injective (value v i))
    (h3 : U.card = 3) (hp : value v i (W i) ≤ value v i U) :
    value v i (W i) < value v i U := by
  apply lt_of_le_of_ne hp
  intro he
  rw [← generic i he] at h3
  by_cases hi : i ∈ P
  · rw [w.pairs i hi] at h3; contradiction
  obtain ⟨g,_,he⟩ := w.paid.bare i hi
  rw [he,card_singleton] at h3; contradiction

namespace SideStart
variable (a : SideStart v C f D h P W s Q N)
include a

theorem no_switch (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (generic : ∀ i, Function.Injective (value v i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (b : Double C t r E A)
    (paid : ∀ i, i ≠ t → Dual v C (A t) (A r) i (A i)) (old : Switch v C t r A)
    (support : Support v C D (A t) ∨ Support v C D (A r))
    (left : ∃ J ⊆ A t, J.card = 2 ∧ ∃ i, value v i (W i) ≤ value v i J)
    (right : ∃ i, value v i (W i) ≤ value v i (A r)) : False := by
  obtain ⟨J,hJ,h2,i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  have ht := a.old.strict3 generic b.first.2
    (hi.trans (value_mono_of_nonnegative _ hv _ hJ))
  have hr := a.old.strict3 generic b.second.2 hj
  obtain ⟨Z,x⟩ := b.blocked_of_switch hv a.rank.tops.mem a.rank.tops.price no paid old
    ⟨i,ht⟩ ⟨j,hr⟩
  exact a.no_block hv h8 generic no no4 x support ⟨J,Or.inl hJ,h2,i,hi⟩

theorem optional_of_descendant (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (b : Mobile v C k t E A) (hr : r ∈ E) (h3 : (A r).card = 3)
    (pair : ∀ i ∈ E, i ≠ r → (A i).card = 2)
    (old : Switch v C t r A) (hi : i ∈ Q) (path : Quartet.Walk (edge v s N) i r) : False := by
  have hrt : r ≠ t := fun e => b.hole (e ▸ hr)
  exact a.rank.optional hv h8 no no4 b hr h3 pair old
    ⟨r,a.descendants (a.inside.1 hi) path,(b.paid _ hrt).1.1⟩

end SideStart

#print axioms SideRank.optional
#print axioms SideStart.no_switch
#print axioms SideStart.optional_of_descendant
end EFXNPlusFive.OneSide
