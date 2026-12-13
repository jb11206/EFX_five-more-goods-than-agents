import EFXNPlusFive.OneSideCut

/-!
# Geometry of all deficiency-two cuts [1363], [1419], [1424]

This is a fact about the original pure neighbourhood. It does not assert
that any particular later selector retains the old active holders.
-/
namespace EFXNPlusFive.OneSide.Cut
open Finset Matching PaidFour TwoTops

variable {I G : Type*} [Fintype I] [DecidableEq I] [DecidableEq G]
    {N : I → Finset G} {f : I → G} {A Z P : Finset I} {h : G}
    (c : Cut N f A h)
include c

/-- A second deficiency-two set missing part of A contains the entire
exterior, meets A in a unit-deficient set, and retains all the top labels. -/
theorem crossing (hz : Z.card = (Z.biUnion N).card + 2) (hmiss : ¬ A ⊆ Z) :
    univ \ A ⊆ Z ∧ (A ∩ Z).Nonempty ∧
      (A ∩ Z).card = ((A ∩ Z).biUnion N).card + 1 ∧
      (A ∩ Z).biUnion N = A.biUnion N ∩ Z.biUnion N ∧
      Z.image f = univ.image f := by
  have hproper : A ∩ Z ⊂ A :=
    ⟨inter_subset_left,fun hb => hmiss (hb.trans inter_subset_right)⟩
  have hinner := c.inner _ hproper
  have hcap := c.gap
  have hsum := card_union_add_card_inter A Z
  have hsubmod := neighbour_submodular N A Z
  have h3 : ((A ∪ Z).biUnion N).card + 3 ≤ (A ∪ Z).card := by omega
  have hfull : A ∪ Z = univ := by
    by_contra hne
    have he : Z \ A ⊂ univ \ A := by
      refine ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),?_⟩
      intro hs
      apply hne
      apply Subset.antisymm (subset_univ _)
      intro i hi
      by_cases hm : i ∈ A
      · exact mem_union.mpr (Or.inl hm)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mp (hs (mem_sdiff.mpr ⟨hi,hm⟩))).1)
    have hout := c.outer _ he
    have hle := card_le_card (sdiff_subset_sdiff
      (biUnion_subset_biUnion_of_subset_left N (show Z \ A ⊆ Z from sdiff_subset))
      (Subset.refl (A.biUnion N)))
    have hu : (A ∪ Z).card = A.card + (Z \ A).card := by
      have h := card_sdiff_add_card_inter Z A
      rw [inter_comm Z A] at h
      omega
    have hn : ((A ∪ Z).biUnion N).card =
        (A.biUnion N).card + (Z.biUnion N \ A.biUnion N).card := by
      rw [union_biUnion]
      have hcount := card_union_add_card_inter (A.biUnion N) (Z.biUnion N)
      have hdiff := card_sdiff_add_card_inter (Z.biUnion N) (A.biUnion N)
      rw [inter_comm (Z.biUnion N) (A.biUnion N)] at hdiff
      omega
    omega
  have hout : univ \ A ⊆ Z := by
    intro i hi
    have hm : i ∈ A ∪ Z := by rw [hfull]; exact mem_univ _
    exact (mem_union.mp hm).resolve_left (mem_sdiff.mp hi).2
  have ht := c.total
  have hsum' := hsum
  rw [hfull] at hsum hsubmod
  have hone : (A ∩ Z).card = ((A ∩ Z).biUnion N).card + 1 := by omega
  have hne : (A ∩ Z).Nonempty := card_pos.mp (by omega)
  have hn : (A ∩ Z).biUnion N = A.biUnion N ∩ Z.biUnion N := by
    apply eq_of_subset_of_card_le
    · exact subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
        (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
    have hcount := card_union_add_card_inter (A.biUnion N) (Z.biUnion N)
    rw [← union_biUnion,hfull] at hcount
    omega
  refine ⟨hout,hne,hone,hn,Subset.antisymm (image_mono f (subset_univ _)) ?_⟩
  obtain ⟨a,ha⟩ := hne
  intro g hg
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
  by_cases hja : j ∈ A
  · exact mem_image.mpr ⟨a,(mem_inter.mp ha).2,
      (c.top a (mem_inter.mp ha).1).trans (c.top j hja).symm⟩
  · exact mem_image_of_mem f (hout (mem_sdiff.mpr ⟨hj,hja⟩))

theorem contains_of_fewer_tops (hz : Z.card = (Z.biUnion N).card + 2)
    (hf : (Z.image f).card < (univ.image f).card) : A ⊆ Z := by
  by_contra h
  obtain ⟨_,_,_,_,he⟩ := c.crossing hz h
  rw [he] at hf
  exact lt_irrefl _ hf

theorem h_in (hz : Z.card = (Z.biUnion N).card + 2) : h ∈ Z.image f := by
  obtain ⟨a,ha⟩ := c.nonempty
  by_cases hsub : A ⊆ Z
  · exact mem_image.mpr ⟨a,hsub ha,c.top a ha⟩
  · obtain ⟨_,_,_,_,he⟩ := c.crossing hz hsub
    rw [he]
    exact mem_image.mpr ⟨a,mem_univ _,c.top a ha⟩

theorem two_tops_at_noncentral (hz : Z.card = (Z.biUnion N).card + 2)
    {t : I} (ht : t ∈ Z) (hnt : f t ≠ h) : 2 ≤ (Z.image f).card :=
  one_lt_card.mpr ⟨_,mem_image_of_mem _ ht,h,c.h_in hz,hnt⟩

/-- If one packet is funded in A but rejected in Z, and the tops on
Z fit one physical pair, the only possible global type count is at most two.
In particular the troublesome crossing of [1419] cannot occur. -/
theorem supported_rejection (hz : Z.card = (Z.biUnion N).card + 2)
    (ht : (Z.image f).card ≤ 2) (good : I → Prop)
    (ha : ∃ i ∈ A, good i) (hbad : ∀ i ∈ Z, ¬ good i) :
    (univ.image f).card ≤ 2 := by
  by_contra! h
  have hs := c.contains_of_fewer_tops hz (ht.trans_lt h)
  obtain ⟨i,hi,hg⟩ := ha
  exact hbad _ (hs hi) hg

/-- At a genuine crossing with two physical tops, both top edges and all
eligible pure labels can be seated in Z. No global two-top flexibility
assumption is used. -/
theorem crossing_seats (hz : Z.card = (Z.biUnion N).card + 2)
    (hmiss : ¬ A ⊆ Z) (htwo : (univ.image f).card = 2)
    (hdis : Disjoint (univ.biUnion N) (univ.image f))
    (hp : ∀ Y ⊂ univ, Y.card ≤ (Y.biUnion N).card + 2) :
    Seats (withTop N f) Z (Z.biUnion N ∪ univ.image f) := by
  obtain ⟨_,_,_,_,he⟩ := c.crossing hz hmiss
  apply MatchOn.seats
  · apply (hall_iff_matchOn _ _).mp
    intro Y hy
    have hyu : Y ⊂ univ :=
      ⟨subset_univ _,fun hu => hmiss ((subset_univ A).trans (hu.trans hy))⟩
    rw [neighbours_withTop,card_union_of_disjoint
      (Disjoint.mono (biUnion_subset_biUnion_of_subset_left _ (subset_univ Y))
        (image_mono f (subset_univ Y)) hdis)]
    have hb := hp _ hyu
    by_cases h0 : Y = ∅
    · simp [h0]
    have hpos := card_pos.mpr ((nonempty_iff_ne_empty.mpr h0).image f)
    by_contra! hbad
    exact hmiss ((c.contains_of_fewer_tops (Z := Y) (by omega) (by omega)).trans hy)
  · rw [neighbours_withTop,he]
  · rw [card_union_of_disjoint
      (Disjoint.mono_left (biUnion_subset_biUnion_of_subset_left _ (subset_univ Z)) hdis),htwo,hz]

/-- With an exterior vacancy, any placement of two C packets and all pure
labels at their original floors must keep both C owners in A; every
A-eligible pure label is then physically seated in A. -/
theorem two_inside {t : I} (ht : t ∉ A) (hp : P.card = 2)
    {Q : Finset G} (hs : Seats N ((univ.erase t) \ P) Q) :
    P ⊆ A ∧ Seats N (A \ P) (A.biUnion N) := by
  have hsub : A \ P ⊆ univ.erase t \ P := by
    intro j hj
    obtain ⟨ha,hp'⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => ht (e ▸ ha),mem_univ _⟩,hp'⟩
  obtain ⟨R,_,hr⟩ := hs.restrict hsub
  have hlim := hr.packets_subset.trans
    (biUnion_subset_biUnion_of_subset_left N (show A \ P ⊆ A from sdiff_subset))
  have hcount := hr.card_eq
  have hle := card_le_card hlim
  have ha := card_sdiff_add_card_inter A P
  have hcap := card_le_card (show A ∩ P ⊆ P from inter_subset_right)
  have hg := c.gap
  have he : A ∩ P = P := eq_of_subset_of_card_le inter_subset_right (by omega)
  have he' := eq_of_subset_of_card_le hlim (by omega)
  rw [he'] at hr
  exact ⟨fun i hi => (mem_inter.mp (show i ∈ A ∩ P by rwa [he])).1,hr⟩

#print axioms crossing
#print axioms supported_rejection
#print axioms crossing_seats
#print axioms two_inside
end EFXNPlusFive.OneSide.Cut
