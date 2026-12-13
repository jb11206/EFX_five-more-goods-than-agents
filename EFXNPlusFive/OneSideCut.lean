import EFXNPlusFive.EarlyEntrance

/-!
# Minimal one-sided cut and simultaneous physical vacancies

For the proper homogeneous obstruction in [1360], minimise the deficient
row set within the homogeneous block. The two simultaneous vacancies
from [741],[771] then follow directly by Hall on the two parts. Neither
the initial priority nor an alternating path is changed.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour Early

variable {I G : Type*} [DecidableEq I] [DecidableEq G]
    {N : I → Finset G} {f : I → G} {A D : Finset I} {h : G}

/-- Assemble two seats whose physical rows and labels are disjoint.
The allowed graph need not be disjoint between the sides. -/
theorem join_seats {X Y : Finset I} {P Q : Finset G}
    (xp : Seats N X P) (yq : Seats N Y Q)
    (hxy : Disjoint X Y) (hpq : Disjoint P Q) : Seats N (X ∪ Y) (P ∪ Q) := by
  apply seats_of_restricted_hall
  · rw [card_union_of_disjoint hxy,card_union_of_disjoint hpq,xp.card_eq,yq.card_eq]
  intro R hr
  obtain ⟨L,hL,hx⟩ := xp.restrict (show R ∩ X ⊆ X from inter_subset_right)
  obtain ⟨M,hM,hy⟩ := yq.restrict (show R ∩ Y ⊆ Y from inter_subset_right)
  have he : R = R ∩ X ∪ R ∩ Y := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr hr]
  have hd : Disjoint (R ∩ X) (R ∩ Y) := Disjoint.mono inter_subset_right inter_subset_right hxy
  have hcount : R.card = (L ∪ M).card := by
    rw [card_union_of_disjoint (Disjoint.mono hL hM hpq),
      ← hx.card_eq,← hy.card_eq,← card_union_of_disjoint hd,← he]
  rw [hcount]
  apply card_le_card
  apply subset_inter _ (union_subset_union hL hM)
  exact union_subset
    (hx.packets_subset.trans (biUnion_subset_biUnion_of_subset_left _ inter_subset_left))
    (hy.packets_subset.trans (biUnion_subset_biUnion_of_subset_left _ inter_subset_left))

variable [Fintype I]

/-- A minimal homogeneous pure deficiency-two side and its complement. -/
structure Cut (N : I → Finset G) (f : I → G) (A : Finset I) (h : G) : Prop where
  proper : A ⊂ univ
  top : ∀ i ∈ A, f i = h
  gap : A.card = (A.biUnion N).card + 2
  inner : ∀ Y ⊂ A, Y.card ≤ (Y.biUnion N).card + 1
  outer : ∀ Y ⊂ univ \ A, Y.card ≤ (Y.biUnion N \ A.biUnion N).card
  total : (univ : Finset I).card = (univ.biUnion N).card + 3

theorem find_cut (htot : (univ : Finset I).card = (univ.biUnion N).card + 3)
    (hproper : ∀ Y ⊂ univ, Y.card ≤ (Y.biUnion N).card + 2)
    (hd : D ⊂ univ) (hh : (D.image f).card = 1)
    (hg : D.card = (D.biUnion N).card + 2) :
    ∃ A ⊆ D, ∃ h, Cut N f A h := by
  classical
  obtain ⟨h,he⟩ := card_eq_one.mp hh
  let W := D.powerset.filter (fun A => A.card = (A.biUnion N).card + 2)
  have hW : D ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl D),hg⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image W Finset.card ⟨D,hW⟩
  obtain ⟨hsub,hgap⟩ := mem_filter.mp hA
  have had := mem_powerset.mp hsub
  have hpr : A ⊂ univ := ⟨subset_univ _,fun ha => hd.2 (ha.trans had)⟩
  refine ⟨A,had,h,hpr,?_,hgap,?_,?_,htot⟩
  · intro i hi
    have hi' := mem_image_of_mem f (had hi)
    rwa [he,mem_singleton] at hi'
  · intro Y hy
    have hprY : Y ⊂ univ := ⟨subset_univ _,fun hu => hpr.2 (hu.trans hy.1)⟩
    have h2 := hproper Y hprY
    by_contra! hbad
    have hYW : Y ∈ W := mem_filter.mpr
      ⟨mem_powerset.mpr (hy.1.trans had),by omega⟩
    exact (not_lt_of_ge (hmin _ hYW)) (card_lt_card hy)
  · intro Y hy
    have hdis : Disjoint A Y := disjoint_left.mpr
      (fun _ hi hj => (mem_sdiff.mp (hy.1 hj)).2 hi)
    have hprY : A ∪ Y ⊂ univ := by
      refine ⟨subset_univ _,?_⟩
      intro heq
      apply hy.2
      intro i hi
      exact (mem_union.mp (heq (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
    have h2 := hproper _ hprY
    rw [card_union_of_disjoint hdis,union_biUnion] at h2
    have heq : A.biUnion N ∪ Y.biUnion N =
        A.biUnion N ∪ (Y.biUnion N \ A.biUnion N) := by
      ext x
      simp only [mem_union,mem_sdiff]
      tauto
    rw [heq] at h2
    have hle := card_union_le (A.biUnion N) (Y.biUnion N \ A.biUnion N)
    omega

namespace Cut
variable (c : Cut N f A h)
include c

theorem nonempty : A.Nonempty := card_pos.mp (by have := c.gap; omega)

theorem outside_card :
    (univ \ A).card = (univ.biUnion N \ A.biUnion N).card + 1 := by
  have hi := card_sdiff_add_card_eq_card (subset_univ A)
  have hn := card_sdiff_add_card_eq_card (biUnion_subset_biUnion_of_subset_left N (subset_univ A))
  have := c.total
  have := c.gap
  omega

theorem inner_seating {a : I} (ha : a ∈ A) :
    ∃ z ∈ A.erase a, Seats N ((A.erase a).erase z) (A.biUnion N) := by
  apply seats_one_vacant (biUnion_subset_biUnion_of_subset_left N (erase_subset a A))
  · have := card_erase_add_one ha
    have := c.gap
    omega
  · intro Y hy
    exact c.inner Y ⟨hy.trans (erase_subset _ _),fun hu => (subset_erase.mp hy).2 (hu ha)⟩

theorem outer_seating {b : I} (hb : b ∉ A) :
    Seats N ((univ \ A).erase b) (univ.biUnion N \ A.biUnion N) := by
  have hb' : b ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _,hb⟩
  apply seats_of_restricted_hall
  · have := card_erase_add_one hb'
    have := c.outside_card
    omega
  · intro Y hy
    apply le_trans (c.outer Y
      ⟨hy.trans (erase_subset _ _),fun hu => (subset_erase.mp hy).2 (hu hb')⟩)
    apply card_le_card
    intro g hg
    obtain ⟨hY,hA⟩ := mem_sdiff.mp hg
    exact mem_inter.mpr ⟨hY,mem_sdiff.mpr
      ⟨biUnion_subset_biUnion_of_subset_left N (subset_univ Y) hY,hA⟩⟩

/-- Every prescribed inside/outside pair can be exposed simultaneously,
with a third vacant row in A and all physical singleton labels retained. -/
theorem expose {a b : I} (ha : a ∈ A) (hb : b ∉ A) :
    ∃ z ∈ A, z ≠ a ∧ Seats N (univ \ {a,b,z}) (univ.biUnion N) := by
  obtain ⟨z,hz,hin⟩ := c.inner_seating ha
  have hout := c.outer_seating hb
  have hzA := (mem_erase.mp hz).2
  have hdis : Disjoint ((A.erase a).erase z) ((univ \ A).erase b) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp (mem_of_mem_erase hj)).2 (mem_of_mem_erase (mem_of_mem_erase hi))
  have hp : Disjoint (A.biUnion N) (univ.biUnion N \ A.biUnion N) :=
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  have hm := join_seats hin hout hdis hp
  have he : (A.erase a).erase z ∪ (univ \ A).erase b = univ \ {a,b,z} := by
    ext i
    simp only [mem_union,mem_erase,mem_sdiff,mem_univ,mem_insert,mem_singleton]
    grind
  rw [he,union_comm (A.biUnion N),sdiff_union_of_subset
    (biUnion_subset_biUnion_of_subset_left N (subset_univ A))] at hm
  exact ⟨z,hzA,(mem_erase.mp hz).1,hm⟩
end Cut

variable [Fintype G] {rank : I → ℕ} {B : I → Finset G} {v : I → G → ℝ}

/-- The cut and its simultaneous vacancies are obtained on the original
selected eight-set. No later cap or fresh selector is an input. -/
theorem cut_of_initial (i : Initial322 v rank B) (hv : ∀ i g, 0 ≤ v i g)
    (hn : ¬∃ a : OwnerMap I G, IsEFX v a)
    (hn4 : ¬∃ C' P' B', PaidFour v C' P' B')
    (hd : D ⊂ univ) (hh : (D.image f).card = 1)
    (hg : D.card = (D.biUnion (eligible v (core B))).card + 2) :
    ∃ A ⊆ D, ∃ h, Cut (eligible v (core B)) f A h := by
  obtain ⟨x,hx,hfree,hcov⟩ := i.spare
  apply find_cut _ _ hd hh hg
  · rw [i.three.eligible_union]
    exact i.three.pure_card
  · intro Y hy
    exact i.three.proper_defect_two hv hn hn4 hx hfree (Or.inl hcov) hy.ne

#print axioms Cut.expose
#print axioms cut_of_initial
end EFXNPlusFive.OneSide
