import EFXNPlusFive.MobileShrink

/-!
# The moving singleton cannot accompany a triple and two pairs

Shrink the active triple to an affordable head at its eventual holder.
A failed one-vacancy matching would trap the original vacancy and
triple together, below their active maxima on every exterior receipt.
Such a side needs two different active maxima but has only one place
for them. No purchase at the formerly vacant row is postulated.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops

variable {I G : Type*} [DecidableEq I] {N : I → Finset I} {P Z Y : Finset I}
  {s u : I} {v : I → G → ℝ} {C : Finset G} {k : G} {A : I → Finset G} {f : I → G}

theorem deficit_two (h : ∀ i ∈ Y, i ≠ s → i ≠ u → i ∈ N i)
    (bad : ¬ Y.card ≤ (Y.biUnion N).card + 1) :
    s ∈ Y ∧ u ∈ Y.erase s ∧ Y.biUnion N = (Y.erase s).erase u := by
  have hsub : (Y.erase s).erase u ⊆ Y.biUnion N := by
    intro i hi
    obtain ⟨hiu, hi⟩ := mem_erase.mp hi
    obtain ⟨his, hi⟩ := mem_erase.mp hi
    exact mem_biUnion.mpr ⟨i, hi, h i hi his hiu⟩
  have hc := card_le_card hsub
  have hu : u ∈ Y.erase s := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at hc
    by_cases hs : s ∈ Y
    · rw [card_erase_of_mem hs] at hc
      omega
    · rw [erase_eq_of_notMem hs] at hc
      omega
  rw [card_erase_of_mem hu] at hc
  have hs : s ∈ Y := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at hc
    omega
  refine ⟨hs, hu, (eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [card_erase_of_mem hu, card_erase_of_mem hs]
  omega

variable [Fintype I] [Fintype G] [DecidableEq G]

theorem Mobile.shrink_hall (a : Mobile v C k s P A) (rank : Rank v C f)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8) (h7 : (P.biUnion A).card = 7)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k)
    (hu : u ∈ P) (h3 : (A u).card = 3) (hp : ∀ i ∈ P, i ≠ u → (A i).card = 2)
    (z : Shut v C k s A Z) (hY : Y ⊆ Z) :
    Y.card ≤ (Y.biUnion (shrinkSlots v C k A Z s u)).card + 1 := by
  classical
  by_contra bad
  have home (i : I) (hi : i ∈ Y) (his : i ≠ s) (hiu : i ≠ u) :
      i ∈ shrinkSlots v C k A Z s u i := by
    refine mem_shrinkSlots.mpr ⟨mem_erase.mpr ⟨his, hY hi⟩, ?_⟩
    rw [ite_eq_right hiu]
    exact (a.paid i his).1
  obtain ⟨hs, huY, heq⟩ := deficit_two home bad
  have reject (i : I) (hi : i ∈ Y) (Q : Finset G) (hQ : Q ⊆ A u) (hc : Q.card = 2) :
      ¬ AtFloor v C k i Q := by
    intro h
    have hm : u ∈ shrinkSlots v C k A Z s u i := by
      refine mem_shrinkSlots.mpr ⟨mem_erase.mpr
        ⟨(mem_erase.mp huY).1, hY (mem_of_mem_erase huY)⟩, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨Q, hQ, hc, h⟩
    have hm' := mem_biUnion.mpr ⟨i, hi, hm⟩
    rw [heq] at hm'
    exact notMem_erase _ _ hm'
  have low (i : I) (hi : i ∈ Y) :
      v i k < v i (f i) ∧ (∀ j ∉ Z, value v i (A j) < v i (f i)) := by
    have bound (j : I) (_hj : j ∈ Z) (g : G) (hg : g ∈ A j) :
        value v i ((A j).erase g) ≤ max (v i (f i)) (v i k) := by
      by_cases h : j = u
      · subst j
        by_contra hn
        have hle := (lt_of_not_ge hn).le
        exact reject i hi _ (erase_subset _ _) (by rw [card_erase_of_mem hg, h3])
          ⟨fun x hx => (rank.top i x hx).trans ((le_max_left _ _).trans hle),
            (le_max_right _ _).trans hle⟩
      exact (a.small_head hv rank.top i j (fun hj => hp j hj h) g hg).trans (le_max_left _ _)
    have hl := a.low z hv rank.top (hY hi) bound
    exact ⟨hl.1, hl.2.1⟩
  have hout (i : I) (hi : i ∈ Y) (j : I) (hj : j ∉ Y) :
      value v i (A j) < v i (f i) := by
    by_cases hjz : j ∈ Z
    · have hjs : j ≠ s := fun h => hj (h.symm ▸ hs)
      have hju : j ≠ u := fun h => hj (h.symm ▸ mem_of_mem_erase huY)
      by_contra hn
      have hle := le_of_not_gt hn
      have hm : j ∈ shrinkSlots v C k A Z s u i := by
        refine mem_shrinkSlots.mpr ⟨mem_erase.mpr ⟨hjs, hjz⟩, ?_⟩
        rw [ite_eq_right hju]
        exact ⟨fun x hx => (rank.top i x hx).trans hle, (low i hi).1.le.trans hle⟩
      have hm' := mem_biUnion.mpr ⟨i, hi, hm⟩
      rw [heq] at hm'
      exact hj (mem_of_mem_erase (mem_of_mem_erase hm'))
    exact (low i hi).2 j hjz
  have hproper : Y ≠ univ := by
    intro h
    obtain ⟨i, hi⟩ := hw
    exact (low i (by rw [h]; exact mem_univ _)).1.not_ge (hi _ (rank.mark i))
  have hbare := (a.pure rank.mark (fun i hi => (low i hi).1)
    (fun i hi j hj _ => hout i hi j hj)).card_eq
  have hc := card_sdiff_add_card_inter (Y.erase s) P
  have hs' := card_erase_add_one hs
  have hdef := rank.proper Y hproper
  have hu' : u ∈ Y.erase s ∩ P := mem_inter.mpr ⟨huY, hu⟩
  have h1 : (Y.erase s ∩ P).card = 1 := by
    have hpos := card_pos.mpr (show (Y.erase s ∩ P).Nonempty from ⟨u, hu'⟩)
    omega
  have htop : Y.image f ⊆ C \ P.biUnion A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨rank.mark i, ?_⟩
    intro hm
    obtain ⟨j, hj, hfj⟩ := mem_biUnion.mp hm
    have hjy : j ∈ Y := by
      by_contra hn
      exact (hout i hi j hn).not_ge (single_le_sum (fun g _ => hv i g) hfj)
    have hjs : j ≠ s := fun e => a.hole (e ▸ hj)
    have hj' : j ∈ Y.erase s ∩ P := mem_inter.mpr ⟨mem_erase.mpr ⟨hjs, hjy⟩, hj⟩
    have hju : j = u := card_le_one_iff.mp h1.le hj' hu'
    subst j
    obtain ⟨g, hg, hne⟩ := exists_mem_ne (show 1 < (A u).card by omega) (f i)
    have hle : v i (f i) ≤ value v i {g, f i} :=
      single_le_sum (fun x _ => hv i x) (mem_insert_of_mem (mem_singleton_self _))
    exact reject i hi {g, f i} (insert_subset hg (singleton_subset_iff.mpr hfj))
      (card_pair hne) ⟨fun x hx => (rank.top i x hx).trans hle, (low i hi).1.le.trans hle⟩
  have htopc := card_le_card htop
  rw [card_sdiff_of_subset (biUnion_subset_iff_forall_subset.mpr
    (fun j hj => (a.active j hj).2)), h8, h7] at htopc
  have haug := (rank.augment Y hproper).card_le
  rw [neighbours_withTop] at haug
  have hmax := haug.trans (card_union_le _ _)
  omega

theorem Mobile.triple_exit (a : Mobile v C k s P A) (rank : Rank v C f)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (hu : u ∈ P) (h3 : (A u).card = 3) (hp : ∀ i ∈ P, i ≠ u → (A i).card = 2) : False := by
  have h7 : (P.biUnion A).card = 7 := by
    rw [card_biUnion (a.disjoint P), ← add_sum_erase P (fun i => (A i).card) hu, h3,
      sum_eq_card_nsmul (b := 2) (fun i hi => hp i (mem_erase.mp hi).2 (mem_erase.mp hi).1),
      card_erase_of_mem hu, a.three]
    rfl
  obtain ⟨Z, z⟩ := a.shut hv h8 no no4
  by_cases huz : u ∈ Z
  · have hsub : Z.biUnion (shrinkSlots v C k A Z s u) ⊆ Z.erase s :=
      biUnion_subset_iff_forall_subset.mpr (fun _ _ _ hj => (mem_shrinkSlots.mp hj).1)
    obtain ⟨t, ht, hm⟩ := seats_one_vacant hsub (card_erase_add_one z.1).symm
      (fun _ hY => a.shrink_hall rank hv h8 h7 hw hu h3 hp z hY)
    exact a.shrink_exit rank hv h8 hw no no4 hu hp z.1 huz ht hm
  exact a.small_exit rank hv h8 h7.le hw no no4 z
    (fun i hi hip => hp i hip (fun h => huz (h ▸ hi)))

#print axioms Mobile.shrink_hall
#print axioms Mobile.triple_exit
end EFXNPlusFive.FreeHole
