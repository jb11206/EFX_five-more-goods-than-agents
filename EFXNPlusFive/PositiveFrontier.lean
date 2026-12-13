import EFXNPlusFive.PaidFourClose
import EFXNPlusFive.ThreeTopFrontier
import EFXNPlusFive.OneSideQuartet
import EFXNPlusFive.CommonTopBridge

/-!
# Exhaustive physical frontiers after closing the four-pair entrance

At a fixed positive instance the initial priority maximum is chosen
with its full certificate. If there is no EFX allocation, the paid
four-pair alternative is impossible. The remaining rank split has four
outcomes: the marked and flexible outcomes lead to the same actual free
vacancy; a proper homogeneous obstruction with mixed tops leads to the
one-sided vacancy; a common top allows a fresh joint selection.

Each conclusion retains the selected physical receipts and the relevant
priority quantifier. This module asserts no terminal result for any of
these three residual configurations.
-/
namespace EFXNPlusFive.PositiveFrontier
open Finset Early PaidFour CommonJoint CommonTopMenu

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C : Finset G} {h : G} {rank : I → ℕ} {B : I → Finset G}

/-- The common core stays fixed, but the joint maximum can be chosen
afresh at *any* injective priority. -/
def Common (v : I → G → ℝ) (C : Finset G) :=
  ∃ h, Highest v C h ∧ ∀ rank : I → ℕ, Function.Injective rank →
    ∃ O p t m u g, TwoLow v C rank O p t m h u g

/-- Every noncentral vacancy can be chosen on the same side and the
same reference pairs W. -/
def Restricted (v : I → G → ℝ) (C : Finset G) :=
  ∃ f A h P W, (∃ t, f t ≠ h) ∧
    ∀ t, f t ≠ h → ∃ Q X, OneSide.SideStart v C f A h P W t Q X

/-- The old physical seats are retained, including the old owner of the
wanted slot. A free-hole Start alone would not record that owner. -/
def Ordinary (v : I → G → ℝ) (C : Finset G) :=
  ∃ f Q X, PaidThree v C Q X ∧ ∃ s ∈ Q, ∃ P A, FreeHole.Start v C f X s P A

def Residual (v : I → G → ℝ) (C : Finset G) :=
  Common v C ∨ Restricted v C ∨ Ordinary v C

omit [DecidableEq I] in
/-- This is a consequence, not an extra assumption at the entrance.
The generic variant is used here to avoid perturbing a second time. -/
theorem no_four (pos : ∀ i g, 0 < v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (gen : ∀ i, Function.Injective (value v i))
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) :
    ¬∃ D P X, PaidFour v D P X := by
  rintro ⟨_,_,_,s⟩
  exact no (s.complete_generic (fun i g => (pos i g).le) hex gen)

theorem common_of_top {P : Finset I} (pos : ∀ i g, 0 < v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P X, PaidFour v D P X)
    (top : Highest v C h) (paid : PaidThree v C P B) : Common v C := by
  refine ⟨h,top,?_⟩
  intro fresh inj
  rcases layout_or_exit (fun i g => (pos i g).le) (fun i g _ => pos i g)
    hex top paid fresh inj with done|four|⟨O,u,g,p,t,m,layout⟩
  · exact (no done).elim
  · exact (no4 four).elim
  exact ⟨O,p,t,m,u,g,layout.twoLow⟩

theorem dispatch [Nonempty I] (initial : Initial322 v rank B)
    (pos : ∀ i g, 0 < v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (no4 : ¬∃ D P X, PaidFour v D P X) : Residual v (core B) := by
  obtain ⟨f,mem,price⟩ := initial.top
  have nn : ∀ i g, 0 ≤ v i g := fun i g => (pos i g).le
  have hm : 0 < (univ.image f).card := card_pos.mpr (univ_nonempty.image f)
  by_cases one : (univ.image f).card = 1
  · obtain ⟨h,eq⟩ := card_eq_one.mp one
    have same (i : I) : f i = h := mem_singleton.mp (eq ▸ mem_image_of_mem f (mem_univ i))
    have top : Highest v (core B) h := by
      obtain ⟨i⟩ := (inferInstance : Nonempty I)
      exact ⟨same i ▸ mem i,fun r g hg => same r ▸ price r g hg⟩
    exact Or.inl (common_of_top pos hex no no4 top initial.three)
  have mixed : 2 ≤ (univ.image f).card := by omega
  have ordinary (hr : RankSplit.ThreeEntrance (eligible v (core B)) f univ (univ \ core B) ∨
      RankSplit.TwoFlexible (eligible v (core B)) f univ (univ \ core B)) :
      Ordinary v (core B) :=
    ⟨f,FreeHole.marked_or_flexible_start initial.three nn initial.eight mem price hr no no4⟩
  rcases initial.rank_split nn no no4 f mem with marked|same|⟨D,proper,mono,gap⟩|flex
  · exact Or.inr (Or.inr (ordinary (Or.inl marked)))
  · exact (one same).elim
  · obtain ⟨A,_,h,P,W,other,choose⟩ := OneSide.proper_start initial nn no no4
      (show OneSide.Tops v (core B) f from ⟨mem,price⟩) mixed proper mono gap
    exact Or.inr (Or.inl ⟨f,A,h,P,W,other,choose⟩)
  exact Or.inr (Or.inr (ordinary (Or.inr flex)))

theorem at_priority [Nonempty I] (pos : ∀ i g, 0 < v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (gen : ∀ i, Function.Injective (value v i))
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) (inj : Function.Injective rank) :
    ∃ B, Initial322 v rank B ∧ Residual v (core B) := by
  have no4 := no_four pos hex gen no
  rcases Early.entrance v (fun i g => (pos i g).le) hex inj with done|four|⟨B,initial⟩
  · exact (no done).elim
  · exact (no4 four).elim
  exact ⟨B,initial,dispatch initial pos hex no no4⟩

theorem frontier [Nonempty I] (pos : ∀ i g, 0 < v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (gen : ∀ i, Function.Injective (value v i))
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) :
    ∃ C : Finset G, C.card = 8 ∧ Residual v C := by
  have inj := Fin.val_injective.comp (Fintype.equivFin I).injective
  obtain ⟨B,initial,rest⟩ := at_priority pos hex gen no inj
  exact ⟨core B,initial.eight,rest⟩

#print axioms dispatch
#print axioms at_priority
#print axioms frontier
end EFXNPlusFive.PositiveFrontier
