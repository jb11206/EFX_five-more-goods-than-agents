import EFXNPlusFive.Matching

/-!
# Pure labels and chosen top labels

Finite matching part of the paid-four-pair obstruction. Each row has its
eligible pure labels and one *physical* chosen top label. The two sets of
labels are disjoint. No order or price perturbation is used here.

The hypotheses are explicit. The application supplies a failed local
matching around each vacancy; the theorems below do not postulate a
common vacancy choice or identify distinct labels of equal value.
-/

namespace EFXNPlusFive.TwoTops

open Finset EFXNPlusFive.Matching

variable {I G : Type*} [DecidableEq I] [DecidableEq G]

/-- The additional edge uses the selected top itself. -/
def withTop (N : I → Finset G) (f : I → G) (i : I) : Finset G :=
  insert (f i) (N i)

/-- The pure-label bounds needed in the four-pair application. -/
structure Bounds (N : I → Finset G) (f : I → G) (X : Finset I) : Prop where
  separate : Disjoint (X.biUnion N) (X.image f)
  total : X.card = (X.biUnion N).card + 4
  proper : ∀ Y ⊂ X, Y.card ≤ (Y.biUnion N).card + 3
  homogeneous : ∀ Y ⊆ X, (Y.image f).card ≤ 1 → Y.card ≤ (Y.biUnion N).card + 1

/-- After omitting s, the local pure matching has at most two remaining
vacancies, yet the pure-plus-top graph on Z is not matchable. -/
def LocalFailure (N : I → Finset G) (f : I → G) (X : Finset I) (s : I) : Prop :=
  ∃ Z ⊂ X, s ∈ Z ∧ ¬ MatchOn (withTop N f) Z ∧
    ∀ Y ⊆ Z.erase s, Y.card ≤ (Y.biUnion N).card + 2

/-- A proper, inclusion-minimal Hall violation of the augmented graph. -/
structure Block (N : I → Finset G) (f : I → G) (X D : Finset I) : Prop where
  proper : D ⊂ X
  short : (D.biUnion (withTop N f)).card < D.card
  minimal : ∀ Y ⊂ D, Y.card ≤ (Y.biUnion (withTop N f)).card

variable {N : I → Finset G} {f : I → G} {X Y Z D E M : Finset I} {s : I}

omit [DecidableEq I] in
theorem neighbours_withTop (N : I → Finset G) (f : I → G) (X : Finset I) :
    X.biUnion (withTop N f) = X.biUnion N ∪ X.image f := by
  ext g
  simp only [mem_biUnion, withTop, mem_insert, mem_union, mem_image]
  constructor
  · rintro ⟨i,hi,rfl|hm⟩
    · exact Or.inr ⟨i,hi,rfl⟩
    · exact Or.inl ⟨i,hi,hm⟩
  · rintro (⟨i,hi,hg⟩|⟨i,hi,rfl⟩)
    · exact ⟨i,hi,Or.inr hg⟩
    · exact ⟨i,hi,Or.inl rfl⟩

omit [DecidableEq I] in
theorem Bounds.card_withTop (b : Bounds N f X) (hy : Y ⊆ X) :
    (Y.biUnion (withTop N f)).card = (Y.biUnion N).card + (Y.image f).card := by
  rw [neighbours_withTop,card_union_of_disjoint]
  exact Disjoint.mono (biUnion_subset_biUnion_of_subset_left N hy)
    (image_mono f hy) b.separate

/-- Any actual pure seating controls deficiencies, even for arbitrary
subsets of the permitted rows. -/
theorem pure_bound_of_matching {d : ℕ} (h : MatchOn N M) (hd : (X \ M).card ≤ d)
    (hy : Y ⊆ X) : Y.card ≤ (Y.biUnion N).card + d := by
  have h1 := h.hall (Y ∩ M) inter_subset_right
  have h2 := card_le_card (biUnion_subset_biUnion_of_subset_left N
    (show Y ∩ M ⊆ Y from inter_subset_left))
  have h3 : (Y \ M).card ≤ (X \ M).card := card_le_card (sdiff_subset_sdiff hy (Subset.refl _))
  have h4 := card_sdiff_add_card_inter Y M
  omega

theorem localFailure_of_matching (hz : Z ⊂ X) (hs : s ∈ Z)
    (hbad : ¬ MatchOn (withTop N f) Z) (hm : MatchOn N M)
    (hd : (Z.erase s \ M).card ≤ 2) : LocalFailure N f X s :=
  ⟨Z,hz,hs,hbad,fun _ hy => pure_bound_of_matching hm hd hy⟩

omit [DecidableEq I] in
theorem Bounds.all (b : Bounds N f X) (hy : Y ⊆ X) :
    Y.card ≤ (Y.biUnion N).card + 4 := by
  rcases eq_or_ne Y X with h | h
  · subst Y
    exact b.total.le
  have hpr := b.proper Y ⟨hy, fun hx => h (Subset.antisymm hy hx)⟩
  omega

omit [DecidableEq I] in
theorem Bounds.proper_augmented (b : Bounds N f X) (hy : Y ⊂ X) :
    Y.card ≤ (Y.biUnion (withTop N f)).card + 1 := by
  rw [b.card_withTop hy.1]
  by_cases ht : (Y.image f).card ≤ 1
  · have := b.homogeneous _ hy.1 ht
    omega
  have := b.proper _ hy
  omega

omit [DecidableEq I] in
theorem Block.shape (h : Block N f X D) (b : Bounds N f X) :
    D.card = (D.biUnion N).card + 3 ∧ (D.image f).card = 2 ∧
    (D.biUnion (withTop N f)).card + 1 = D.card := by
  have hsmall := h.short
  have hpos : 0 < (D.image f).card :=
    card_pos.mpr ((card_pos.mp (Nat.zero_lt_of_lt hsmall)).image f)
  have hp := b.proper _ h.proper
  have hc := b.card_withTop h.proper.1
  by_cases ht : (D.image f).card ≤ 1
  · have := b.homogeneous _ h.proper.1 ht
    omega
  omega

theorem Block.expose (h : Block N f X D) (b : Bounds N f X) (hs : s ∈ D) :
    Seats (withTop N f) (D.erase s) (D.biUnion (withTop N f)) := by
  have hh : HallOn (withTop N f) (D.erase s) := by
    intro Y hy
    exact h.minimal _ ⟨hy.trans (erase_subset s D),
      fun h' => (subset_erase.mp hy).2 (h' hs)⟩
  apply ((hall_iff_matchOn _ _).mp hh).seats
  · exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  · have := (h.shape b).2.2
    have := card_erase_add_one hs
    omega

/-- A smallest violating set inside Z necessarily contains the original
vacancy, rather than merely some vacant row from a rematching. -/
theorem LocalFailure.block (h : LocalFailure N f X s) (b : Bounds N f X) :
    ∃ D, Block N f X D ∧ s ∈ D := by
  classical
  obtain ⟨Z,hz,_,hbad,hd⟩ := h
  let bad := Z.powerset.filter fun D => (D.biUnion (withTop N f)).card < D.card
  have hne : bad.Nonempty := by
    rcases matchOn_or_violation (withTop N f) Z with h | ⟨Y,hY,hy⟩
    · exact (hbad h).elim
    · exact ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr hY,hy⟩⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image bad Finset.card hne
  obtain ⟨hp,hshort⟩ := mem_filter.mp hD
  have hzD := mem_powerset.mp hp
  have hblock : Block N f X D := by
    refine ⟨⟨hzD.trans hz.1,fun h => hz.2 (h.trans hzD)⟩,hshort,?_⟩
    intro Y hy
    by_contra! hyshort
    exact (not_lt_of_ge (hmin Y (mem_filter.mpr
      ⟨mem_powerset.mpr (hy.1.trans hzD),hyshort⟩))) (card_lt_card hy)
  refine ⟨D,hblock,?_⟩
  by_contra hs
  have := hd D (subset_erase.mpr ⟨hzD,hs⟩)
  have := (hblock.shape b).1
  omega

/-- Two different minimal failures force the same two top labels, and
their union is the entire row set. The intersection has pure defect two. -/
theorem Block.cross (a : Block N f X D) (c : Block N f X E)
    (b : Bounds N f X) (hne : D ≠ E) :
    D ∪ E = X ∧ (D ∩ E).card = ((D ∩ E).biUnion N).card + 2 ∧
    (D ∩ E).image f = D.image f ∧ (D ∩ E).image f = E.image f := by
  obtain ⟨hd,hd2,_⟩ := a.shape b
  obtain ⟨he,he2,_⟩ := c.shape b
  have hx := union_subset a.proper.1 c.proper.1
  have hu := b.all hx
  have hi : D ∩ E ⊆ X := inter_subset_left.trans a.proper.1
  have hiD : D ∩ E ⊂ D := by
    refine ⟨inter_subset_left,fun h => ?_⟩
    have hde : D ⊆ E := h.trans inter_subset_right
    have hlt : D ⊂ E := ⟨hde,fun hed => hne (Subset.antisymm hde hed)⟩
    exact (not_lt_of_ge (c.minimal D hlt)) a.short
  have hsm := neighbour_submodular N D E
  have hcard := card_union_add_card_inter D E
  have him : 2 ≤ ((D ∩ E).image f).card := by
    by_contra! h
    have := b.homogeneous _ hi (by omega)
    omega
  have himD := eq_of_subset_of_card_le
    (image_mono f (show D ∩ E ⊆ D from inter_subset_left)) (by omega)
  have himE := eq_of_subset_of_card_le
    (image_mono f (show D ∩ E ⊆ E from inter_subset_right)) (by omega)
  have hcut := a.minimal _ hiD
  rw [b.card_withTop hi,himD] at hcut
  refine ⟨?_,by omega,himD,himE⟩
  by_contra h
  have := b.proper _ ⟨hx,fun heq => h (Subset.antisymm hx heq)⟩
  omega

/-- In particular, a local failed matching for every vacancy forces
exactly two distinct physical top labels globally. -/
theorem exactly_two (b : Bounds N f X) (h : ∀ s ∈ X, LocalFailure N f X s) :
    (X.image f).card = 2 := by
  have hne : X.Nonempty := card_pos.mp (by have := b.total; omega)
  obtain ⟨s,hs⟩ := hne
  obtain ⟨D,hd,_⟩ := (h s hs).block b
  obtain ⟨t,ht,hto⟩ := (ssubset_iff_of_subset hd.proper.1).mp hd.proper
  obtain ⟨E,he,hte⟩ := (h t ht).block b
  have hdiff : D ≠ E := fun h' => hto (h' ▸ hte)
  obtain ⟨hX,_,hiD,hiE⟩ := hd.cross he b hdiff
  rw [← hX,image_union,← hiD,← hiE,union_idempotent,hiD]
  exact (hd.shape b).2.1

omit [DecidableEq I] in
theorem Bounds.total_withTop (b : Bounds N f X) (ht : (X.image f).card = 2) :
    X.card = (X.biUnion (withTop N f)).card + 2 := by
  rw [b.card_withTop (Subset.refl _),ht,b.total]

/-- Rank and actual per-row exposure. After deleting any prescribed row,
all pure labels and both top labels fit with only one more vacant row. -/
theorem rank_and_vacancies (b : Bounds N f X) (ht : (X.image f).card = 2) :
    HasRank (withTop N f) X (X.card - 2) ∧
    ∀ s ∈ X, ∃ r ∈ X.erase s,
      Seats (withTop N f) ((X.erase s).erase r) (X.biUnion (withTop N f)) := by
  have hc := b.total_withTop ht
  constructor
  · have he : X.card - 2 = (X.biUnion (withTop N f)).card := by omega
    rw [he]
    refine rank_of_defect (Subset.refl _) hc ?_
    intro Y hy
    by_cases heq : Y = X
    · subst Y
      exact hc.le
    have := b.proper_augmented (show Y ⊂ X from
      ⟨hy,fun h' => heq (Subset.antisymm hy h')⟩)
    omega
  intro s hs
  apply seats_one_vacant (biUnion_subset_biUnion_of_subset_left _ (erase_subset s X))
  · have := card_erase_add_one hs
    omega
  intro Y hy
  exact b.proper_augmented ⟨hy.trans (erase_subset s X),
    fun h' => (subset_erase.mp hy).2 (h' hs)⟩

/-- The whole combinatorial conclusion, including local and global
exposure certificates. -/
theorem obstruction (b : Bounds N f X) (h : ∀ s ∈ X, LocalFailure N f X s) :
    (X.image f).card = 2 ∧ HasRank (withTop N f) X (X.card - 2) ∧
    (∀ s ∈ X, ∃ r ∈ X.erase s,
      Seats (withTop N f) ((X.erase s).erase r) (X.biUnion N ∪ X.image f)) ∧
    (∀ s ∈ X, ∃ D, Block N f X D ∧ s ∈ D ∧
      D.card = (D.biUnion N).card + 3 ∧ (D.image f).card = 2 ∧
      ∀ i ∈ D, Seats (withTop N f) (D.erase i) (D.biUnion N ∪ D.image f)) := by
  have ht := exactly_two b h
  obtain ⟨hr,hv⟩ := rank_and_vacancies b ht
  refine ⟨ht,hr,by simpa only [neighbours_withTop] using hv,?_⟩
  intro s hs
  obtain ⟨D,hd,hsD⟩ := (h s hs).block b
  obtain ⟨h3,h2,_⟩ := hd.shape b
  refine ⟨D,hd,hsD,h3,h2,?_⟩
  intro i hi
  simpa only [neighbours_withTop] using hd.expose b hi

end EFXNPlusFive.TwoTops
