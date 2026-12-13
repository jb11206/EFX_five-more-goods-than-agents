import EFXNPlusFive.PaidSource
import EFXNPlusFive.TwoTops

/-!
# Pure bounds for the two-top matching argument

The homogeneous bound is the separate homogeneous-top case. Nothing
about a prescribed choice of tops is needed here except membership in C.
-/

namespace EFXNPlusFive.PaidFour
open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P : Finset I} {B : I → Finset G}
  (h : PaidFour v C P B)

include h

theorem eligible_all : univ.biUnion (eligible v C) = univ \ C := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_eligible.mp hi).1⟩
  · exact h.seats.packets_subset.trans
      (biUnion_subset_biUnion_of_subset_left (eligible v C) (subset_univ _))

theorem bounds [DecidableEq I] (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    {f : I → G} (hf : ∀ i, f i ∈ C)
    (hom : ∀ Y ⊆ (univ : Finset I), (Y.image f).card ≤ 1 →
      Y.card ≤ (Y.biUnion (eligible v C)).card + 1) :
    TwoTops.Bounds (eligible v C) f univ := by
  refine ⟨?_, ?_, ?_, hom⟩
  · rw [h.eligible_all]
    apply disjoint_left.mpr
    intro x hx him
    obtain ⟨i, _, rfl⟩ := mem_image.mp him
    exact (mem_sdiff.mp hx).2 (hf i)
  · rw [card_univ, h.eligible_all, h.card_singletons]
  · intro Y hY
    exact h.proper_defect_three hv hex no (ne_of_ssubset hY)

#print axioms bounds
end EFXNPlusFive.PaidFour
