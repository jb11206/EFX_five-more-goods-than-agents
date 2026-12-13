import EFXNPlusFive.TwoTops

/-! The static paid-three rank split from [1360]. All label sets are physical.
This is the matching classification, not a claim that the resulting allocation
branches have been closed. -/
namespace EFXNPlusFive.RankSplit
open Finset EFXNPlusFive.Matching EFXNPlusFive.TwoTops

variable {I G : Type*} [DecidableEq I] [DecidableEq G]

/-- A full matching with the original pure labels retained and exactly
three distinct physical chosen tops. -/
def ThreeEntrance (N : I → Finset G) (f : I → G) (X : Finset I) (S : Finset G) : Prop :=
  ∃ Q, S ⊆ Q ∧ Seats (withTop N f) X Q ∧
    (Q \ S).card = 3 ∧ Q \ S ⊆ X.image f

/-- Two chosen top labels, and an exact seating of all labels except for
one arbitrary specified vacant row. -/
def TwoFlexible (N : I → Finset G) (f : I → G) (X : Finset I) (S : Finset G) : Prop :=
  (X.image f).card = 2 ∧
  ∀ r ∈ X, Seats (withTop N f) (X.erase r) (S ∪ X.image f)

variable {N : I → Finset G} {f : I → G} {X M Y : Finset I} {S : Finset G}

theorem full_seats_three (hp : Seats N M S) (hm : M ⊆ X)
    (hS : X.biUnion N = S) (hc : X.card = S.card + 3)
    (hfull : MatchOn (withTop N f) X) : ThreeEntrance N f X S := by
  obtain ⟨g,hg,hn,hr⟩ := hp
  have hp' : Seats (withTop N f) M S :=
    ⟨g,hg,fun i => mem_insert_of_mem (hn i),hr⟩
  obtain ⟨Q,hSQ,hq⟩ := hfull.extend_seats hp' hm
  have hcount := card_sdiff_add_card_eq_card hSQ
  have hcap := hq.card_eq
  refine ⟨Q,hSQ,hq,by omega,?_⟩
  have hlim := hq.packets_subset
  rw [neighbours_withTop,hS] at hlim
  intro g hg
  exact (mem_union.mp (hlim (mem_sdiff.mp hg).1)).resolve_left (mem_sdiff.mp hg).2

omit [DecidableEq I] in
theorem aug_card (hS : X.biUnion N = S) (hs : Disjoint S (X.image f))
    (hy : Y ⊆ X) :
    (Y.biUnion (withTop N f)).card = (Y.biUnion N).card + (Y.image f).card := by
  rw [neighbours_withTop,card_union_of_disjoint]
  exact Disjoint.mono
    (by simpa only [hS] using biUnion_subset_biUnion_of_subset_left N hy)
    (image_mono f hy) hs

/-- If pure deficiency is at most two on every proper set, the genuine
alternatives are three retained top tickets, a common top, a proper
homogeneous deficiency-two cut, or full flexibility with two top labels. -/
theorem classify (hp : Seats N M S) (hm : M ⊆ X)
    (hS : X.biUnion N = S) (hc : X.card = S.card + 3)
    (hs : Disjoint S (X.image f))
    (hproper : ∀ Y ⊂ X, Y.card ≤ (Y.biUnion N).card + 2) :
    ThreeEntrance N f X S ∨ (X.image f).card = 1 ∨
      (∃ D ⊂ X, (D.image f).card = 1 ∧ D.card = (D.biUnion N).card + 2) ∨
      TwoFlexible N f X S := by
  classical
  by_cases hfull : MatchOn (withTop N f) X
  · exact Or.inl (full_seats_three hp hm hS hc hfull)
  by_cases hblock : ∃ D ⊂ X, (D.image f).card = 1 ∧ D.card = (D.biUnion N).card + 2
  · exact Or.inr (Or.inr (Or.inl hblock))
  have hphall : ∀ Y ⊂ X, Y.card ≤ (Y.biUnion (withTop N f)).card := by
    intro Y hy
    by_cases hne : Y.Nonempty
    · have ht : 0 < (Y.image f).card := card_pos.mpr (hne.image f)
      have haug := aug_card hS hs hy.1
      have hbound := hproper Y hy
      by_cases hone : (Y.image f).card = 1
      · have hneq : Y.card ≠ (Y.biUnion N).card + 2 :=
          fun hbad => hblock ⟨Y,hy,hone,hbad⟩
        omega
      · omega
    · have he : Y = ∅ := not_nonempty_iff_eq_empty.mp hne
      simp [he]
  have hXshort : (X.biUnion (withTop N f)).card < X.card := by
    by_contra! h
    refine hfull ((hall_iff_matchOn _ _).mp (fun Y hy => ?_))
    by_cases heq : Y = X
    · simpa only [heq] using h
    · exact hphall Y ⟨hy, fun hr => heq (Subset.antisymm hy hr)⟩
  have htpos : 0 < (X.image f).card :=
    card_pos.mpr ((card_pos.mp (by omega : 0 < X.card)).image f)
  have haug := aug_card hS hs (Subset.refl X)
  rw [hS] at haug
  have htt : (X.image f).card = 1 ∨ (X.image f).card = 2 := by omega
  rcases htt with hone | htwo
  · exact Or.inr (Or.inl hone)
  · refine Or.inr (Or.inr (Or.inr ⟨htwo,?_⟩))
    intro r hr
    have hh : HallOn (withTop N f) (X.erase r) := by
      intro Y hy
      exact hphall Y ⟨hy.trans (erase_subset _ _),fun h => (subset_erase.mp hy).2 (h hr)⟩
    apply ((hall_iff_matchOn _ _).mp hh).seats
    · have hwhole : X.biUnion (withTop N f) = S ∪ X.image f := by
        rw [neighbours_withTop,hS]
      rw [← hwhole]
      exact biUnion_subset_biUnion_of_subset_left (withTop N f) (erase_subset r X)
    · have hcard := card_erase_add_one hr
      rw [card_union_of_disjoint hs]
      omega

#print axioms classify
end EFXNPlusFive.RankSplit
