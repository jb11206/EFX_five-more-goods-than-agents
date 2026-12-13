import EFXNPlusFive.CrossUniversal
import EFXNPlusFive.CrossOriginalArms

/-!
# Only two names can support inner U-complements

The original pair at p can replace y by any dearer c in U. Hence
the residual y+d+(U minus c) fails to buy a largest core atom at every
row. The argument uses no assumption about b versus d. In particular
the three-class and two-name-in-one-class branches of the spare
orientation are both impossible already at the original maximum.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t h p α : I} {R A : I → Finset G} {k z g u x y b l m : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]


structure TwoNames (v : I → G → ℝ) (C U S T : Finset G) (X : Finset I)
    (p s : I) (a b c : G) : Prop where
  sides : Duet (jGraph v C S T) X p s
  triple : U = {a,b,c}
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  left : ∀ i ∈ X, Parallel (jGraph v C S T) X p i →
    ∀ g ∈ U, Clears v C S i (U.erase g) → g = a
  right : ∀ i ∈ X, Parallel (jGraph v C S T) X s i →
    ∀ g ∈ U, Clears v C S i (U.erase g) → g = b
  leftPay : Clears v C S p (U.erase a)
  rightPay : Clears v C S s (U.erase b)

theorem Court.two_names (a : Court v C U S T X D Y R z k) {s : I}
    (conf : Confined v C U S T X) (hp : p ∈ X) (hs : s ∈ X)
    (apart : ¬ Parallel (jGraph v C S T) X p s)
    (hc : g ∈ U) (miss : ∀ i ∈ X, ¬ Clears v C S i (U.erase g)) :
    ∃ u b, TwoNames v C U S T X p s u b g := by
  obtain ⟨u, hu, high⟩ := a.attain _ hp
  obtain ⟨b, hb, head⟩ := a.attain _ hs
  have up := a.charge _ hp _ high
  have bs := a.charge _ hs _ head
  have ub : u ≠ b := fun he => apart (conf _ hb _ hp _ hs (he ▸ up) bs)
  have ug : u ≠ g := fun he => miss _ hp (he ▸ up)
  have bg : b ≠ g := fun he => miss _ hs (he ▸ bs)
  have eq : U = {u,b,g} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hu (insert_subset hb (singleton_subset_iff.mpr hc)))
    rw [a.retained.1,card_insert_of_notMem (by simp [ub,ug]),card_pair bg]
  have label (i : I) (hi : i ∈ X) (h : G) (hh : h ∈ U) (buy : Clears v C S i (U.erase h)) :
      (h = u ∧ Parallel (jGraph v C S T) X p i) ∨
      (h = b ∧ Parallel (jGraph v C S T) X s i) := by
    rw [eq, mem_insert, mem_insert, mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, conf _ hu _ hp _ hi up buy⟩
    · exact Or.inr ⟨rfl, conf _ hb _ hs _ hi bs buy⟩
    exact (miss _ hi buy).elim
  have all (i : I) (hi : i ∈ X) :
      Parallel (jGraph v C S T) X p i ∨ Parallel (jGraph v C S T) X s i := by
    obtain ⟨h, hh, buy⟩ := a.attain _ hi
    exact (label i hi h hh (a.charge _ hi _ buy)).imp And.right And.right
  refine ⟨u, b, ⟨hp, hs, apart, all⟩, eq, ub, ug, bg, ?_, ?_, up, bs⟩
  · intro i hi hx h hh buy
    exact ((label i hi h hh buy).resolve_right (fun h' =>
      apart (a.low.trans hi hx h'.2.symm))).1
  intro i hi hx h hh buy
  exact ((label i hi h hh buy).resolve_left (fun h' =>
    apart (a.low.trans hi h'.2 hx.symm))).1

variable [Fintype I] {P E Z : Finset I} {N B W : I → Finset G} {f : I → G}
  {s r e q w : I} {d : G}

theorem Docket.smallSupport (a : Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k) :
    ∃ u h c, TwoNames v C U (outerS v C U X) (X.biUnion (headS v C U)) X p s u h c := by
  obtain ⟨c, hc, high⟩ := a.fork.one_heavy a.confined a.chamber.first
  have miss (i : I) (_ : i ∈ X) :
      ¬ Clears v C (outerS v C U X) i (U.erase c) := by
    intro buy
    exact (a.first_cut hc (high y a.yY) i).not_ge
      ((buy.1 _ (a.mark i)).trans (value_mono_of_nonnegative v a.hv _
        ((subset_insert d (U.erase c)).trans (subset_insert y _))))
  obtain ⟨u, h, names⟩ := a.fork.two_names a.confined a.chamber.first a.chamber.hole a.apart hc miss
  exact ⟨u, h, c, names⟩

#print axioms Court.two_names
#print axioms Docket.smallSupport
end EFXNPlusFive.FreeHole
