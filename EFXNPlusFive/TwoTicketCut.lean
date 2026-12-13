import EFXNPlusFive.TwoFlexibleReduction

/-!
# Actual exterior singleton owners in the two-ticket cut

An exterior label is outside the active inventory and has no eligible
buyer in Z. The original positions of these labels determine the sole
remaining exterior row t. Nothing is assumed about t's old packet.
-/

namespace EFXNPlusFive.TwoFlexibleReduction
open Finset Matching PaidFour TwoTops

variable {I G : Type*}
  {v : I → G → ℝ} {C U : Finset G} {P Z R : Finset I}
  {W : I → Finset G} {f b : I → G} {t : I}

/-- A single base atom on every row except t; exactly two of them are
active. No material from U has yet been used. -/
structure Base (v : I → G → ℝ) (C U : Finset G) (R : Finset I)
    (t : I) (b : I → G) : Prop where
  low : U ⊆ C
  two : R.card = 2
  hole : t ∉ R
  image : ∀ g, g ∉ U ↔ ∃ i, i ≠ t ∧ b i = g
  inj : ∀ i j, i ≠ t → j ≠ t → b i = b j → i = j
  active : ∀ i, i ≠ t → (b i ∈ C ↔ i ∈ R)
  paid : ∀ i, i ≠ t → ∀ g ∈ C, v i g ≤ v i (b i)

/-- The exterior singletons are the original W receipts. -/
structure Cut (v : I → G → ℝ) (C U : Finset G) (W : I → Finset G)
    (Z R : Finset I) (t : I) (b : I → G) : Prop extends Base v C U R t b where
  outside : t ∉ Z
  inner : R ⊆ Z
  old : ∀ i ∉ Z, i ≠ t → W i = {b i}
  reject : ∀ i ∈ Z, ∀ j ∉ Z, j ≠ t → ∃ g ∈ C, v i (b j) < v i g

variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- K consists of actual exterior labels, not merely as many labels as
there are exterior rows minus one. -/
theorem outer (u : PaidThree v C P W)
    (hd : Z.card = (Z.biUnion (eligible v C)).card + 2)
    {K : Finset G} (hK : K = (univ \ C) \ Z.biUnion (eligible v C)) :
    ∃ t ∉ Z, (∀ i ∉ Z, i ≠ t → ∃ q ∈ K, W i = {q}) ∧
      ∀ q ∈ K, ∃ i ∉ Z, i ≠ t ∧ W i = {q} := by
  classical
  have hkd (q : G) (hq : q ∈ K) : q ∉ C ∧ q ∉ Z.biUnion (eligible v C) := by
    rw [hK] at hq
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hq
    exact ⟨(mem_sdiff.mp hs).2, hn⟩
  have hown (q : G) (hq : q ∈ K) : ∃ i, W i = {q} := by
    obtain ⟨i, hi⟩ := u.outside q (hkd q hq).1
    have hn : i ∉ P := fun hp => (hkd q hq).1 ((u.active i hp).2 hi)
    obtain ⟨r, _, hb⟩ := u.bare i hn
    rw [hb, mem_singleton] at hi
    exact ⟨i, by rw [hi, hb]⟩
  let X := univ.filter (fun i => ∃ q ∈ K, W i = {q})
  have hx (i : I) : i ∈ X ↔ ∃ q ∈ K, W i = {q} := by simp [X]
  have hxo : X ⊆ univ \ Z := by
    intro i hi
    obtain ⟨q, hq, hb⟩ := (hx i).mp hi
    refine mem_sdiff.mpr ⟨mem_univ _, fun hiZ => (hkd q hq).2 ?_⟩
    refine mem_biUnion.mpr ⟨i, hiZ, mem_eligible.mpr ⟨(hkd q hq).1, ?_⟩⟩
    exact fun g hg => by simpa [hb, value] using u.paid i g hg
  have hxu : X.biUnion W = K := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hq
      obtain ⟨r, hr, hb⟩ := (hx i).mp hi
      rw [hb, mem_singleton] at hm
      rwa [hm]
    · intro hq
      obtain ⟨i, hi⟩ := hown q hq
      exact mem_biUnion.mpr ⟨i, (hx i).2 ⟨q, hq, hi⟩, by rw [hi]; exact mem_singleton_self _⟩
  have hdis : (↑X : Set I).PairwiseDisjoint W := by
    intro i _ j _ hij
    exact disjoint_left.mpr (fun {q} hi hj => hij (u.unique _ _ q hi hj))
  have hcard : K.card = X.card := by
    rw [← hxu, card_biUnion hdis, sum_eq_card_nsmul (b := 1)]
    · simp
    · intro i hi
      obtain ⟨q, _, he⟩ := (hx i).mp hi
      rw [he, card_singleton]
  have hks : Z.biUnion (eligible v C) ⊆ univ \ C := by
    rw [← u.eligible_union]
    exact biUnion_subset_biUnion_of_subset_left _ (subset_univ _)
  have hkc := card_sdiff_add_card_eq_card hks
  rw [← hK] at hkc
  have hc : ((univ \ Z) \ X).card = 1 := by
    have := card_sdiff_add_card_eq_card hxo
    have := card_sdiff_add_card_eq_card (subset_univ Z)
    have := u.pure_card
    omega
  obtain ⟨t, ht⟩ := card_eq_one.mp hc
  have hmt : t ∈ (univ \ Z) \ X := by rw [ht]; exact mem_singleton_self _
  have htX : t ∉ X := (mem_sdiff.mp hmt).2
  refine ⟨t, (mem_sdiff.mp (mem_sdiff.mp hmt).1).2, ?_, ?_⟩
  · intro i hi hit
    apply (hx i).1
    by_contra hn
    have hmem : i ∈ (univ \ Z) \ X :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hi⟩, hn⟩
    rw [ht, mem_singleton] at hmem
    exact hit hmem
  · intro q hq
    obtain ⟨i, hi⟩ := hown q hq
    have hm : i ∈ X := (hx i).2 ⟨q, hq, hi⟩
    exact ⟨i, (mem_sdiff.mp (hxo hm)).2, fun he => htX (he ▸ hm), hi⟩


/-- Combine the exact Z matching with the old exterior packets. -/
theorem make_cut (u : PaidThree v C P W)
    (hf : ∀ i, f i ∈ C) (htop : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hflex : RankSplit.TwoFlexible (eligible v C) f univ (univ \ C))
    (hproper : Z ≠ univ) (hd : Z.card = (Z.biUnion (eligible v C)).card + 2) :
    ∃ t R b, Cut v C (C \ univ.image f) W Z R t b := by
  classical
  let D := Z.biUnion (eligible v C)
  let H := univ.image f
  let K := (univ \ C) \ D
  have hh : H ⊆ C := image_subset_iff.mpr (fun i _ => hf i)
  have hdC (x : G) (hx : x ∈ D) : x ∉ C := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (mem_eligible.mp hi).1
  have hkd (x : G) (hx : x ∈ K) : x ∉ C ∧ x ∉ D :=
    ⟨(mem_sdiff.mp (mem_sdiff.mp hx).1).2, (mem_sdiff.mp hx).2⟩
  obtain ⟨t, ht, hout, hall⟩ := outer u hd (K := K) rfl
  obtain ⟨_, a, ha, he, him⟩ := tickets hflex hproper hd
  have ho (i : I) (hi : i ∉ Z) (hit : i ≠ t) := hout i hi hit
  let b (i : I) : G := if hi : i ∈ Z then a ⟨i, hi⟩
    else if hit : i ≠ t then (ho i hi hit).choose else f i
  have hbz (i : I) (hi : i ∈ Z) : b i = a ⟨i, hi⟩ := dite_eq_left hi
  have hbo (i : I) (hi : i ∉ Z) (hit : i ≠ t) : b i ∈ K ∧ W i = {b i} := by
    simp only [b, dite_eq_right hi, dite_eq_left hit]
    exact (ho i hi hit).choose_spec
  have hib (i : I) (hi : i ∈ Z) : b i ∈ D ∪ H := by
    rw [hbz i hi]
    exact him ▸ mem_image_of_mem _ (mem_attach _ _)
  have himg (x : G) (hx : x ∈ D ∪ H) : ∃ i ∈ Z, b i = x := by
    change x ∈ Z.biUnion (eligible v C) ∪ univ.image f at hx
    rw [← him] at hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact ⟨i.1, i.2, hbz i.1 i.2⟩
  have hsep (i : I) (hi : i ∈ Z) (j : I) (hj : j ∉ Z) (hjt : j ≠ t) :
      b i ≠ b j := by
    intro heq
    have hmem := hib i hi
    rw [heq] at hmem
    obtain ⟨hnc, hnd⟩ := hkd _ (hbo j hj hjt).1
    exact (mem_union.mp hmem).elim hnd (fun hx => hnc (hh hx))
  have hinj (i j : I) (hit : i ≠ t) (hjt : j ≠ t) (heq : b i = b j) : i = j := by
    by_cases hi : i ∈ Z
    · by_cases hj : j ∈ Z
      · rw [hbz i hi, hbz j hj] at heq
        exact congrArg Subtype.val (ha heq)
      · exact (hsep i hi j hj hjt heq).elim
    by_cases hj : j ∈ Z
    · exact (hsep j hj i hi hit heq.symm).elim
    exact u.unique _ _ (b i) (by rw [(hbo i hi hit).2]; exact mem_singleton_self _)
      (by rw [(hbo j hj hjt).2, heq]; exact mem_singleton_self _)
  let R := Z.filter (fun i => b i ∈ C)
  have hr (i : I) : i ∈ R ↔ i ∈ Z ∧ b i ∈ C := mem_filter
  have hrt : R ⊆ Z := filter_subset _ _
  have hR : R.image b = H := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (mem_union.mp (hib i (hrt hi))).resolve_left
        (fun h => hdC _ h ((hr i).mp hi).2)
    · intro hx
      obtain ⟨i, hi, heq⟩ := himg x (mem_union_right _ hx)
      exact mem_image.mpr ⟨i, (hr i).2 ⟨hi, heq.symm ▸ hh hx⟩, heq⟩
  have hnt (i : I) (hi : i ∈ Z) : i ≠ t := fun heq => ht (heq ▸ hi)
  have htwo : R.card = 2 := by
    have hbi : Set.InjOn b (↑R : Set I) :=
      fun i hi j hj => hinj i j (hnt _ (hrt hi)) (hnt _ (hrt hj))
    rw [← card_image_of_injOn hbi, hR]
    exact hflex.1
  refine ⟨t, R, b, ⟨⟨sdiff_subset, htwo, fun hm => ht (hrt hm), ?_, hinj, ?_, ?_⟩,
    ht, hrt, fun i hi hit => (hbo i hi hit).2, ?_⟩⟩
  · intro x
    constructor
    · intro hx
      by_cases hmem : x ∈ D ∪ H
      · obtain ⟨i, hi, heq⟩ := himg _ hmem
        exact ⟨i, hnt i hi, heq⟩
      have hxc : x ∉ C := fun hc => hx (mem_sdiff.mpr ⟨hc, fun hh => hmem (mem_union_right _ hh)⟩)
      have hxk : x ∈ K := mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _, hxc⟩, fun hd => hmem (mem_union_left _ hd)⟩
      obtain ⟨i, hi, hit, heq⟩ := hall x hxk
      have he' := (hbo i hi hit).2.symm.trans heq
      exact ⟨i, hit, singleton_inj.mp he'⟩
    · rintro ⟨i, hit, rfl⟩ hx
      obtain ⟨hic, hih⟩ := mem_sdiff.mp hx
      by_cases hi : i ∈ Z
      · exact (mem_union.mp (hib i hi)).elim (fun hd => hdC _ hd hic) hih
      · exact (hkd _ (hbo i hi hit).1).1 hic
  · intro i hit
    rw [hr]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    exact by_contra fun hi => (hkd _ (hbo i hi hit).1).1 h
  · intro i hit g hg
    by_cases hi : i ∈ Z
    · have hel : b i = f i ∨ b i ∈ eligible v C i := by
        rw [hbz i hi]
        exact mem_insert.mp (he ⟨i, hi⟩)
      rcases hel with heq | hel
      · rw [heq]; exact htop i g hg
      · exact (mem_eligible.mp hel).2 _ hg
    · simpa [(hbo i hi hit).2, value] using u.paid i g hg
  · intro i hi j hj hjt
    obtain ⟨hnc, hnd⟩ := hkd _ (hbo j hj hjt).1
    by_contra hn
    exact hnd (mem_biUnion.mpr ⟨i, hi, mem_eligible.mpr
      ⟨hnc, fun g hg => le_of_not_gt (fun hl => hn ⟨g, hg, hl⟩)⟩⟩)

#print axioms outer
#print axioms make_cut
end EFXNPlusFive.TwoFlexibleReduction
