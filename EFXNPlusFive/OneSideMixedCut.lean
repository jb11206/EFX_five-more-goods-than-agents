import EFXNPlusFive.OneSideReady

/-!
# A minimal mixed crossing and its genuine exterior receipts

The original pure-plus-top seats are needed only on this crossing,
not for each missing row. This is the local form of the two-ticket
construction. All exterior witnesses continue to refer to the same
map W, chosen among paid 222 assignments only.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops
open EFXNPlusFive.TwoFlexibleReduction (outer edge bare_wanted Move Blocked)

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C L U Y : Finset G} {h : G} {t i : I}
    {P D Z R : Finset I} {W : I → Finset G} {f b : I → G}

structure Minimal (v : I → G → ℝ) (C : Finset G) (f : I → G) (W : I → Finset G)
    (D Z : Finset I) (Y U : Finset G) : Prop extends Crossing v C f W D Z Y U where
  small : ∀ T ⊂ Z, T.card ≤ (T.biUnion (eligible v C)).card + 1

theorem Crossing.minimal (x : Crossing v C f W D Z Y U) (d : SideRank v C D f h) :
    ∃ T ⊆ Z, Minimal v C f W D T Y U := by
  classical
  let M := Z.powerset.filter (fun T => T.card = (T.biUnion (eligible v C)).card + 2)
  have hne : M.Nonempty := ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),x.gap⟩⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image M Finset.card hne
  obtain ⟨hs,hg⟩ := mem_filter.mp ht
  have htz := mem_powerset.mp hs
  have hm : ¬ D ⊆ T := fun hh => x.miss (hh.trans htz)
  have htne : T ≠ univ := by rintro rfl; exact hm (subset_univ _)
  have hb : Blocked v C f W T Y U := ⟨htne,hg,x.left,x.right,x.apart,
    fun i hi => x.low i (htz hi),x.wantA,x.wantB⟩
  refine ⟨T,htz,⟨hb,hm,x.count,x.partition,
    d.cut.crossing_seats hg hm x.count d.disjoint (fun _ hy => d.proper _ hy.ne)⟩,?_⟩
  intro B hB
  have hp := d.proper B (by rintro rfl; exact hB.2 (subset_univ _))
  by_contra! hh
  exact (card_lt_card hB).not_ge (hmin B
    (mem_filter.mpr ⟨mem_powerset.mpr (hB.1.trans htz),by omega⟩))

theorem Crossing.ticket_cut (x : Crossing v C f W D Z Y U)
    (u : PaidThree v C P W) (top : Tops v C f) :
    ∃ t R b, TwoFlexibleReduction.Cut v C (C \ univ.image f) W Z R t b := by
  have hf := top.mem
  have htop := top.price
  have hd := x.gap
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
  obtain ⟨a, ha, he, him⟩ := x.seats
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
    exact x.count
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

theorem Cap222.move (c : TwoFlexibleReduction.Cut v C L W Z R t b) (a : Cap222 v C L P W)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (hi : i ∉ Z) (hit : i ≠ t) : ∃ d, Move v C L W R t i b d := by
  classical
  apply c.move_from _ _ hi hit
  · intro S hS
    obtain ⟨s, hs, hfree⟩ := a.clear S hS
    exact ⟨s, hs, fun j hj he => hfree _ hj he.2.2⟩
  · intro r hrz hrt hfirst g hg
    have hro : r ∉ Z ∧ r ≠ t := ⟨hrz, hrt⟩
    have hr := c.old _ hrz hrt
    have hstrict : value v t (W t) < v t (b r) := by
      obtain ⟨j, hj⟩ := bare_wanted a.paid hv h8 no no4 hr
      unfold edge at hj
      rw [hr] at hj
      have hlt : value v j (W j) < v j (b r) := by simpa [value] using hj
      by_cases he : j = t
      · rwa [he] at hlt
      by_cases hz : j ∈ Z
      · obtain ⟨g, hg, hl⟩ := c.reject j hz r hro.1 hro.2
        exact ((a.paid.paid j g hg).not_gt (hlt.trans hl)).elim
      · have hl : v j (b j) < v j (b r) := by simpa [c.old j hz he, value] using hlt
        exact ((hfirst j he).not_gt hl).elim
    exact (a.paid.paid t g hg).trans hstrict.le


#print axioms Crossing.minimal
#print axioms Crossing.ticket_cut
#print axioms Cap222.move
end EFXNPlusFive.OneSide
