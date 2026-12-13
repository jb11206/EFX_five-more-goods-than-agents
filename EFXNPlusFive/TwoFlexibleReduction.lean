import EFXNPlusFive.ThreeDefect
import EFXNPlusFive.Quartet
import EFXNPlusFive.BasicCases
import Mathlib.Tactic.Linarith

/-!
# The capped selector and the two-ticket cut

In the fully flexible two-top case optimise the half-sum cap on the
six remaining active labels, and then maximise the uncapped sum. All
sets of prices and receipts below are the original labelled ones.
-/

namespace EFXNPlusFive
open Finset Matching PaidFour TwoTops

variable {I G : Type*} {v : I → G → ℝ} {C U A B : Finset G}
  {P Z : Finset I} {W : I → Finset G} {f : I → G}

/-- Improving whole-packet rotations preserve the paid-three inventory,
including the changed set of active holders. -/
theorem PaidThree.permute (u : PaidThree v C P W) (σ : Equiv.Perm I)
    (hgain : ∀ i, value v i (W i) ≤ value v i (W (σ i))) :
    PaidThree v C (P.map σ.symm.toEmbedding) (fun i => W (σ i)) := by
  have hs (i : I) : i ∈ P.map σ.symm.toEmbedding ↔ σ i ∈ P := by
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      simpa using hj
    · intro hi
      exact mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply _⟩
  refine ⟨by rw [card_map, u.three], fun i hi => u.active _ ((hs i).1 hi),
    fun i hi => u.bare _ (fun hh => hi ((hs i).2 hh)), ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, hi⟩ := u.outside g hg
    exact ⟨σ.symm i, by simpa using hi⟩
  · exact fun i j g hi hj => σ.injective (u.unique _ _ g hi hj)
  · exact fun i g hg => (u.paid i g hg).trans (hgain i)
  · intro _ i j g hg
    exact (u.efx i (σ j) g hg).trans (hgain i)

namespace TwoFlexibleReduction
noncomputable section

def edge (v : I → G → ℝ) (W : I → Finset G) (i j : I) : Prop :=
  value v i (W i) < value v i (W j)

variable [Fintype I]

def capped (v : I → G → ℝ) (U : Finset G) (W : I → Finset G) : ℝ :=
  ∑ i, min (value v i (W i)) (value v i U / 2)

structure Selected (v : I → G → ℝ) (C U : Finset G) (P : Finset I) (W : I → Finset G) :
    Prop where
  paid : PaidThree v C P W
  cap : ∀ {Q X}, PaidThree v C Q X → capped v U X ≤ capped v U W
  tie : ∀ {Q X}, PaidThree v C Q X → capped v U W ≤ capped v U X →
    (∑ i, value v i (X i)) ≤ ∑ i, value v i (W i)

theorem select [Fintype G] (u : PaidThree v C P W) (U : Finset G) :
    ∃ Q X, Selected v C U Q X := by
  classical
  let all : Finset (I → Finset G) := univ.filter (fun X => ∃ Q, PaidThree v C Q X)
  have hne : all.Nonempty := ⟨W, mem_filter.mpr ⟨mem_univ _, P, u⟩⟩
  obtain ⟨D, hd, hmax⟩ := exists_max_image all (capped v U) hne
  let best := all.filter (fun X => capped v U D ≤ capped v U X)
  have hne' : best.Nonempty := ⟨D, mem_filter.mpr ⟨hd, le_rfl⟩⟩
  obtain ⟨X, hx, hsum⟩ := exists_max_image best (fun X => ∑ i, value v i (X i)) hne'
  obtain ⟨hm, hl⟩ := mem_filter.mp hx
  obtain ⟨Q, hq⟩ := (mem_filter.mp hm).2
  refine ⟨Q, X, hq, ?_, ?_⟩
  · intro R Y hy
    exact (hmax Y (mem_filter.mpr ⟨mem_univ _, R, hy⟩)).trans hl
  · intro R Y hy hle
    exact hsum Y (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, R, hy⟩, hl.trans hle⟩)

theorem Selected.clear (a : Selected v C U P W) : Quartet.Clear (edge v W) := by
  apply Quartet.clear_of_no_rotation
  intro σ hσ hh
  have hgain (i : I) : value v i (W i) ≤ value v i (W (σ i)) := by
    rcases hσ i with he | h
    · rw [he]
    · exact le_of_lt h
  have hpaid := a.paid.permute σ hgain
  have hcap : capped v U W ≤ capped v U (fun i => W (σ i)) :=
    sum_le_sum (fun i _ => min_le_min_right _ (hgain i))
  obtain ⟨i, hi⟩ := hh
  exact (a.tie hpaid hcap).not_gt (sum_lt_sum (fun i _ => hgain i) ⟨i, mem_univ _, hi⟩)

variable [DecidableEq G]

/-- Flexibility gives the actual full seating on every proper deficiency-two
cut, with both global top labels, not just two abstract positions. -/
theorem tickets [DecidableEq I] {N : I → Finset G} {S : Finset G}
    (hflex : RankSplit.TwoFlexible N f univ S)
    (hproper : Z ≠ univ) (hd : Z.card = (Z.biUnion N).card + 2) :
    Z.image f = univ.image f ∧
      Seats (withTop N f) Z (Z.biUnion N ∪ univ.image f) := by
  obtain ⟨s, hs, hout⟩ := (ssubset_iff_of_subset (subset_univ Z)).mp
    (ssubset_of_subset_of_ne (subset_univ Z) hproper)
  have sub : Z ⊆ univ.erase s := subset_erase.mpr ⟨subset_univ _, hout⟩
  have hm := (hflex.2 s hs).matchOn.mono sub
  have hc := hm.card_le
  rw [neighbours_withTop] at hc
  have hu := card_union_le (Z.biUnion N) (Z.image f)
  have htop := hflex.1
  have he : Z.image f = univ.image f :=
    eq_of_subset_of_card_le (image_mono f (subset_univ Z)) (by omega)
  refine ⟨he, hm.seats ?_ ?_⟩
  · rw [neighbours_withTop, he]
  · rw [← he]
    have ht := card_le_card (image_mono f (subset_univ Z))
    omega

/-- A proper cut with two holes which rejects both claimed triples.
The displayed sets are *physical* subsets of C and no top partition is
included as a hypothesis. -/
structure Blocked [Fintype G] (v : I → G → ℝ) (C : Finset G) (f : I → G)
    (W : I → Finset G) (Z : Finset I) (A B : Finset G) : Prop where
  proper : Z ≠ univ
  gap : Z.card = (Z.biUnion (eligible v C)).card + 2
  left : A.card = 3 ∧ A ⊆ C
  right : B.card = 3 ∧ B ⊆ C
  apart : Disjoint A B
  low : ∀ i ∈ Z, value v i A < v i (f i) ∧ value v i B < v i (f i)
  wantA : ∃ i, value v i (W i) < value v i A
  wantB : ∃ i, value v i (W i) < value v i B


theorem Blocked.partition [Fintype G] [DecidableEq I]
    (b : Blocked v C f W Z A B) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8) (hf : ∀ i, f i ∈ C)
    (hflex : RankSplit.TwoFlexible (eligible v C) f univ (univ \ C)) :
    A ∪ B = C \ univ.image f := by
  have he := (tickets hflex b.proper b.gap).1
  have hsub : univ.image f ⊆ C := image_subset_iff.mpr (fun i _ => hf i)
  apply eq_of_subset_of_card_le
  · intro x hx
    refine mem_sdiff.mpr ⟨union_subset b.left.2 b.right.2 hx, ?_⟩
    rw [← he]
    intro hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    rcases mem_union.mp hx with ha | hb
    · exact (b.low i hi).1.not_ge (single_le_sum (fun g _ => hv i g) ha)
    · exact (b.low i hi).2.not_ge (single_le_sum (fun g _ => hv i g) hb)
  · rw [card_sdiff_of_subset hsub, h8, hflex.1, card_union_of_disjoint b.apart,
      b.left.1, b.right.1]

/-- On Z every new paid assignment saturates the half-sum cap. If all of
the remaining exterior except t is unchanged, giving t either strictly
preferred triple already contradicts the capped objective. -/
theorem Selected.no_remount [Fintype G] (a : Selected v C U P W) (b : Blocked v C f W Z A B)
    (hU : A ∪ B = U) (hf : ∀ i, f i ∈ C)
    {Q : Finset I} {X : I → Finset G} (hX : PaidThree v C Q X)
    {t : I} (hkeep : ∀ i ∉ Z, i ≠ t → X i = W i)
    (ha : value v t (W t) < value v t A)
    (hb : value v t (W t) < value v t B)
    (ht : value v t (W t) < value v t (X t)) : False := by
  have hsum (i : I) : value v i U = value v i A + value v i B := by
    rw [← hU]
    exact sum_union b.apart
  have hlt : value v t (W t) < value v t U / 2 := by
    rw [hsum]
    linarith
  have hstrict : min (value v t (W t)) (value v t U / 2) <
      min (value v t (X t)) (value v t U / 2) := by
    rw [min_eq_left hlt.le]
    exact lt_min ht hlt
  apply (a.cap hX).not_gt
  apply sum_lt_sum _ ⟨t, mem_univ _, hstrict⟩
  intro i _
  by_cases hi : i ∈ Z
  · have hpaid := hX.paid i (f i) (hf i)
    obtain ⟨hA, hB⟩ := b.low i hi
    have hle : value v i U / 2 ≤ value v i (X i) := by rw [hsum]; linarith
    rw [min_eq_right hle]
    exact min_le_right _ _
  by_cases hit : i = t
  · subst i
    exact hstrict.le
  rw [hkeep i hi hit]

end
end TwoFlexibleReduction

#print axioms TwoFlexibleReduction.select
#print axioms TwoFlexibleReduction.Selected.clear
#print axioms TwoFlexibleReduction.tickets
#print axioms TwoFlexibleReduction.Blocked.partition
#print axioms TwoFlexibleReduction.Selected.no_remount
end EFXNPlusFive
