import EFXNPlusFive.OneSideMixedCap

/-!
# Two independently exposable parts inside a minimal mixed obstruction

Rather than carry histories of individual rematches, expose one row
in each of two fixed sets from Hall inequalities. All goods in the
second label set are strictly cheaper than the top on the first set.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C U Y J : Finset G} {h k : G} {t i : I}
    {P D Z R X M : Finset I} {W : I → Finset G} {f b : I → G}

namespace Counter
variable (x : Counter v C f W D Z Y U R t b)
include x

theorem low_pair (w : PaidThree v C P W) (top : Tops v C f)
    (hv : ∀ i g, 0 ≤ v i g) (hJ : J ⊆ Y ∨ J ⊆ U) (h2 : J.card = 2) (i : I) :
    value v i J ≤ value v i (W i) := by
  by_cases hi : i ∈ Z
  · apply le_trans _ (w.paid i _ (top.mem i))
    rcases hJ with hJ | hJ
    · exact (value_mono_of_nonnegative v hv _ hJ).trans (x.low _ hi).1.le
    · exact (value_mono_of_nonnegative v hv _ hJ).trans (x.low _ hi).2.le
  apply x.pairs i hi J _ h2
  rw [← x.partition]
  exact hJ.elim (fun hh => hh.trans subset_union_left) (fun hh => hh.trans subset_union_right)

/-- A weak subpair witness must be the exceptional old exterior pair,
not just a different pair at a weakly lower price. -/
theorem old_pair (w : PaidThree v C P W) (top : Tops v C f)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (hJ : J ⊆ Y) (h2 : J.card = 2) (hbuy : value v i (W i) ≤ value v i J) :
    i = t ∧ W t = J := by
  have he := generic i (le_antisymm hbuy (x.low_pair w top hv (Or.inl hJ) h2 i))
  have hi : i ∉ Z := fun hz => (x.low _ hz).1.not_ge
    (((w.paid i _ (top.mem i)).trans hbuy).trans (value_mono_of_nonnegative v hv _ hJ))
  have hit : i = t := by
    by_contra hne
    have hE := generic i (le_antisymm ((x.protect _ hi hne).1.trans hbuy)
      (value_mono_of_nonnegative v hv _ hJ))
    have := x.left.1
    rw [hE,h2] at this
    contradiction
  exact ⟨hit,hit ▸ he⟩
end Counter

/-- The inner part X is homogeneous. A k row may be chosen anywhere
outside D, and is then in the other part M. -/
structure Zones (N : I → Finset G) (f : I → G) (Z X M : Finset I) (h k : G) : Prop where
  partition : X ∪ M = Z
  apart : Disjoint X M
  nonempty : X.Nonempty
  first : ∀ i ∈ X, f i = h
  last : ∀ i ∉ Z, f i = h
  second : ∃ j ∈ M, f j = k
  diff : h ≠ k
  all : univ.image f = {h,k}
  left : ∀ q ∈ X, Seats N (X.erase q) (X.biUnion N)
  right : ∀ m ∈ M, Seats N (M.erase m) (Z.biUnion N \ X.biUnion N)

theorem Minimal.zones (x : Minimal v C f W D Z Y U) (d : SideRank v C D f h)
    {s : I} (hs : f s ≠ h) :
    ∃ X M, Zones (eligible v C) f Z X M h (f s) := by
  classical
  let N := eligible v C
  obtain ⟨ho,_,hg,_,_⟩ := d.cut.crossing x.gap x.miss
  let A := (D ∩ Z).powerset.filter (fun B => B.card = (B.biUnion N).card + 1)
  have ha : A.Nonempty :=
    ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hg⟩⟩
  obtain ⟨X,hx,hmin⟩ := exists_min_image A Finset.card ha
  obtain ⟨hsub,hgX⟩ := mem_filter.mp hx
  have hxD : X ⊆ D := (mem_powerset.mp hsub).trans inter_subset_left
  have hxZ : X ⊆ Z := (mem_powerset.mp hsub).trans inter_subset_right
  have hxne : X.Nonempty := card_pos.mp (by omega)
  have hsD : s ∉ D := fun h' => hs (d.cut.top s h')
  have hsZ : s ∈ Z := ho (mem_sdiff.mpr ⟨mem_univ _,hsD⟩)
  have hpart : X ∪ (Z \ X) = Z := by ext i; simp; grind
  have hdis : Disjoint X (Z \ X) :=
    disjoint_left.mpr (fun _ hX hh => (mem_sdiff.mp hh).2 hX)
  have hall : univ.image f = {h,f s} := by
    symm
    apply eq_of_subset_of_card_le
    · obtain ⟨i,hi⟩ := hxne
      exact insert_subset (mem_image.mpr ⟨i,mem_univ _,d.cut.top _ (hxD hi)⟩)
        (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ _)))
    · rw [x.count,card_pair hs.symm]
  refine ⟨X,Z \ X,hpart,hdis,hxne,fun i hi => d.cut.top i (hxD hi),?_,
    ⟨s,mem_sdiff.mpr ⟨hsZ,fun h' => hsD (hxD h')⟩,rfl⟩,hs.symm,hall,?_,?_⟩
  · intro i hi
    exact d.cut.top _ (by by_contra h'; exact hi (ho (mem_sdiff.mpr ⟨mem_univ _,h'⟩)))
  · intro q hq
    apply seats_of_restricted_hall
    · have := card_erase_add_one hq
      change (X.erase q).card = (X.biUnion N).card
      omega
    intro Y hy
    have hY : Y ⊂ X := ⟨hy.trans (erase_subset _ _),fun hh => (subset_erase.mp hy).2 (hh hq)⟩
    have hYsub := hY.1.trans (mem_powerset.mp hsub)
    have hYZ : Y ⊂ Z := ⟨hY.1.trans hxZ,fun hh => hY.2 (hxZ.trans hh)⟩
    rw [inter_eq_left.mpr (biUnion_subset_biUnion_of_subset_left _ hY.1)]
    have hp : Y.card ≤ (Y.biUnion N).card + 1 := x.small Y hYZ
    change Y.card ≤ (Y.biUnion N).card
    by_contra! hbad
    exact (card_lt_card hY).not_ge (hmin Y
      (mem_filter.mpr ⟨mem_powerset.mpr hYsub,by omega⟩))
  · intro m hm
    apply seats_of_restricted_hall
    · have h1 := card_erase_add_one hm
      have h2 := card_sdiff_add_card_eq_card hxZ
      have h3 := card_sdiff_add_card_eq_card (biUnion_subset_biUnion_of_subset_left N hxZ)
      have h4 : Z.card = (Z.biUnion N).card + 2 := x.gap
      change ((Z \ X).erase m).card = (Z.biUnion N \ X.biUnion N).card
      omega
    intro Y hy
    have hY := hy.trans (erase_subset _ _)
    have hu : X ∪ Y ⊂ Z := by
      refine ⟨union_subset hxZ (hY.trans sdiff_subset),?_⟩
      intro hz
      exact (subset_erase.mp hy).2 ((mem_union.mp (hz (mem_sdiff.mp hm).1)).resolve_left
        (mem_sdiff.mp hm).2)
    have hd := Disjoint.mono_right hY hdis
    have hp : (X ∪ Y).card ≤ ((X ∪ Y).biUnion N).card + 1 := x.small _ hu
    rw [card_union_of_disjoint hd,union_biUnion,union_comm,← card_sdiff_add_card] at hp
    have hl : Y.card ≤ (Y.biUnion N \ X.biUnion N).card := by omega
    apply hl.trans
    apply card_le_card
    intro g hg
    obtain ⟨hy',hx'⟩ := mem_sdiff.mp hg
    exact mem_inter.mpr ⟨hy',mem_sdiff.mpr
      ⟨biUnion_subset_biUnion_of_subset_left N (hY.trans sdiff_subset) hy',hx'⟩⟩

#print axioms Counter.old_pair
#print axioms Minimal.zones
end EFXNPlusFive.OneSide
