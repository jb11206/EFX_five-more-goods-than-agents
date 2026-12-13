import EFXNPlusFive.ThreeTopCapped
import EFXNPlusFive.ThreeTickets
import EFXNPlusFive.TwoFlexibleReduction

/-!
# The three independent blocks in the distinct-ticket case

The labels on each side are the original pure neighbourhoods. We do
not assume that different selectors agree on any active price.
-/

namespace EFXNPlusFive.ThreeTop

open Finset Matching PaidFour TwoFlexibleReduction

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C A B : Finset G} {P Z D : Finset I}
  {f : I → G} {seed W : I → Finset G} {i t j : I} {cap : I → ℝ}

structure Frame (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (f : I → G) (seed : I → Finset G) : Prop where
  nn : ∀ k x, 0 ≤ v k x
  eight : C.card = 8
  paid : PaidThree v C P seed
  pair : ∀ k ∈ P, (seed k).card = 2
  mark : ∀ k, f k ∈ C
  top : ∀ k g, g ∈ C → v k g ≤ v k (f k)
  inj : Set.InjOn f ↑P
  proper : ∀ Y : Finset I, Y ≠ univ → Y.card ≤ (Y.biUnion (eligible v C)).card + 2

/-- The proper-set reduction needs only the original 222 seed. -/
theorem frame_of_seed (u : PaidThree v C P seed) (hv : ∀ k x, 0 ≤ v k x)
    (h8 : C.card = 8) (hp : ∀ k ∈ P, (seed k).card = 2)
    (hf : ∀ k, f k ∈ C) (ht : ∀ k g, g ∈ C → v k g ≤ v k (f k))
    (hi : Set.InjOn f ↑P) (no : ¬∃ a : OwnerMap I G, IsEFX v a)
    (nf : ¬∃ C' P' B', PaidFour v C' P' B') : Frame v C P f seed := by
  have hsmall := (seed_legal u hp).size
  have hn : ¬ C ⊆ P.biUnion seed := fun h => by have := card_le_card h; omega
  obtain ⟨x,hx,hout⟩ := not_subset.mp hn
  have hfree (k : I) : x ∉ seed k := by
    intro hk
    by_cases hkp : k ∈ P
    · exact hout (mem_biUnion.mpr ⟨k,hkp,hk⟩)
    obtain ⟨y,hy,hb⟩ := u.bare k hkp
    rw [hb,mem_singleton] at hk
    exact hy (hk ▸ hx)
  exact ⟨hv,h8,u,hp,hf,ht,hi,fun _ hs =>
    u.proper_defect_two hv no nf hx hfree (Or.inr hp) hs⟩

/-- The two holes of Z are occupied by exactly the two indicated
designated rows in the fixed seed. -/
structure Located (v : I → G → ℝ) (C : Finset G) (P : Finset I) (f : I → G)
    (seed : I → Finset G) (j : I) (Z : Finset I) : Prop where
  member : j ∈ P
  active : Z ∩ P = P.erase j
  gap : Z.card = (Z.biUnion (eligible v C)).card + 2
  top : Z.image f = (P.erase j).image f
  pure : (Z \ P).biUnion seed = Z.biUnion (eligible v C)

omit [Fintype I] in
theorem pure_stock (u : PaidThree v C P seed) (Y : Finset I) :
    ((Y \ P).biUnion seed).card = (Y \ P).card ∧
      (Y \ P).biUnion seed ⊆ Y.biUnion (eligible v C) := by
  constructor
  · have hdis : (↑(Y \ P) : Set I).PairwiseDisjoint seed := by
      intro a _ b _ hn
      exact disjoint_left.mpr fun {g} ha hb => hn (u.unique _ _ g ha hb)
    rw [card_biUnion hdis, sum_eq_card_nsmul (b := 1)]
    · simp
    · intro k hk
      obtain ⟨x,_,hb⟩ := u.bare k (mem_sdiff.mp hk).2
      rw [hb,card_singleton]
  · intro x hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,he⟩ := u.bare k (mem_sdiff.mp hk).2
    rw [he,mem_singleton] at hx
    subst x
    refine mem_biUnion.mpr ⟨k,(mem_sdiff.mp hk).1,mem_eligible.mpr ⟨hy,?_⟩⟩
    intro g hg
    simpa [he,value] using u.paid k g hg

theorem Frame.locate (w : Frame v C P f seed) (b : Blocked v C f W Z A B) :
    ∃ j, Located v C P f seed j Z ∧ A ∪ B = C \ (P.erase j).image f := by
  have hmarks : Z.image f ⊆ C \ (A ∪ B) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨w.mark _,?_⟩
    intro hm
    rcases mem_union.mp hm with ha|hb
    · exact (b.low _ hk).1.not_ge (single_le_sum (fun x _ => w.nn k x) ha)
    exact (b.low _ hk).2.not_ge (single_le_sum (fun x _ => w.nn k x) hb)
  have hab := union_subset b.left.2 b.right.2
  have h6 : (A ∪ B).card = 6 := by rw [card_union_of_disjoint b.apart,b.left.1,b.right.1]
  have h2 : (Z.image f).card ≤ 2 := by
    have := card_le_card hmarks
    rwa [card_sdiff_of_subset hab,w.eight,h6] at this
  obtain ⟨hpure,hsub⟩ := pure_stock w.paid Z
  have hpc := card_le_card hsub
  have hgap := b.gap
  have hsize := card_sdiff_add_card_inter Z P
  have hini : Set.InjOn f (↑(Z ∩ P) : Set I) := fun _ hr _ ht =>
    w.inj (mem_inter.mp hr).2 (mem_inter.mp ht).2
  have hms := image_mono f (show Z ∩ P ⊆ Z from inter_subset_left)
  have hc := card_le_card hms
  rw [card_image_of_injOn hini] at hc
  have hzp : (Z ∩ P).card = 2 := by omega
  have htop : (Z ∩ P).image f = Z.image f := eq_of_subset_of_card_le hms (by
    rw [card_image_of_injOn hini,hzp]; exact h2)
  have h1 : (P \ (Z ∩ P)).card = 1 := by
    rw [card_sdiff_of_subset inter_subset_right,w.paid.three,hzp]
  obtain ⟨j,hj⟩ := card_eq_one.mp h1
  obtain ⟨hjp,hout⟩ := mem_sdiff.mp (show j ∈ P \ (Z ∩ P) by
    rw [hj]; exact mem_singleton_self _)
  have he : Z ∩ P = P.erase j := eq_of_subset_of_card_le
    (subset_erase.mpr ⟨inter_subset_right,hout⟩) (by
      rw [card_erase_of_mem hjp,w.paid.three,hzp])
  rw [he] at htop
  have hmarks' : Z.image f = C \ (A ∪ B) := eq_of_subset_of_card_le hmarks (by
    rw [card_sdiff_of_subset hab,w.eight,h6,← htop,card_image_of_injOn
      (show Set.InjOn f (↑(P.erase j) : Set I) from fun _ ha _ hb =>
        w.inj (mem_of_mem_erase ha) (mem_of_mem_erase hb)),
      card_erase_of_mem hjp,w.paid.three])
  refine ⟨j,⟨hjp,he,hgap,htop.symm,eq_of_subset_of_card_le hsub (by omega)⟩,?_⟩
  rw [htop,hmarks',Finset.sdiff_sdiff_eq_self hab]

omit [Fintype I] in
theorem Located.out (h : Located v C P f seed j Z) : j ∉ Z := by
  intro hj
  have hu := mem_inter.mpr ⟨hj,h.member⟩
  rw [h.active] at hu
  exact notMem_erase _ _ hu

omit [Fintype I] in
theorem Located.out_only (h : Located v C P f seed j Z) {k : I} (hk : k ∈ P)
    (ho : k ∉ Z) : k = j := by
  by_contra hn
  have hu := mem_erase.mpr ⟨hn,hk⟩
  rw [← h.active] at hu
  exact ho (mem_inter.mp hu).1

/-- Any strict improvement on either offer has the same sponsor. The
price bound on the exterior purists will be supplied by a two-ticket cut. -/
theorem Frame.located_selected (w : Frame v C P f seed)
    (sel : ThreeTop.Selected v C P seed cap i W)
    (hc : TripleCaps v (C \ P.image f) cap) (hi : i ∈ P)
    (b : Blocked v C f W Z A B)
    (hpure : ∀ k ∉ Z, k ∉ P →
      value v k A ≤ value v k (seed k) ∧ value v k B ≤ value v k (seed k)) :
    Located v C P f seed i Z ∧ Offers v C P f W i A B := by
  obtain ⟨j,h,hpart⟩ := w.locate b
  have he (k : I) (hk : k ≠ j) :
      value v k A ≤ value v k (W k) ∧ value v k B ≤ value v k (W k) := by
    by_cases hz : k ∈ Z
    · have ht := sel.legal.paid.paid k _ (w.mark k)
      exact ⟨(b.low _ hz).1.le.trans ht,(b.low _ hz).2.le.trans ht⟩
    have hn : k ∉ P := fun hm => hk (h.out_only hm hz)
    rw [sel.legal.fixed _ hn]
    exact hpure k hz hn
  have o : Offers v C P f W j A B := by
    refine ⟨h.member,b.left.1,b.right.1,b.apart,hpart,?_,?_,?_⟩
    · intro k hk
      rw [← h.active] at hk
      have hl := b.low _ (mem_inter.mp hk).1
      exact ⟨hl.1.le,hl.2.le⟩
    · intro k hk
      have hl := he k (fun hh => hk (hh.symm ▸ h.member))
      exact ⟨fun g _ => (value_mono_of_nonnegative v w.nn k (erase_subset g A)).trans hl.1,
        fun g _ => (value_mono_of_nonnegative v w.nn k (erase_subset g B)).trans hl.2⟩
    · obtain ⟨a,ha⟩ := b.wantA
      obtain ⟨d,hd⟩ := b.wantB
      have ha' : a = j := by_contra fun hn => ha.not_ge (he a hn).1
      have hd' : d = j := by_contra fun hn => hd.not_ge (he d hn).2
      subst a d
      exact ⟨ha,hd⟩
  have hj := sel.sponsor_eq w.nn (fun k _ => w.mark k) (fun k _ => w.top k) w.inj hc hi o
  exact hj ▸ (show Located v C P f seed j Z ∧ Offers v C P f W j A B from ⟨h,o⟩)

/-- Two different blocked selectors exhaust the rows between them.
If their union were proper, their intersection would have deficiency
at least two despite containing at most one designated row. -/
theorem Frame.cover (w : Frame v C P f seed) (u : Located v C P f seed i Z)
    (d : Located v C P f seed j D) (hne : i ≠ j) : Z ∪ D = univ := by
  by_contra hn
  have hu := w.proper (Z ∪ D) hn
  have hsub : (Z ∩ D) ∩ P ⊆ (P.erase i).erase j := by
    intro k hk
    obtain ⟨hkd,hkp⟩ := mem_inter.mp hk
    have h1 := mem_inter.mpr ⟨(mem_inter.mp hkd).1,hkp⟩
    have h2 := mem_inter.mpr ⟨(mem_inter.mp hkd).2,hkp⟩
    rw [u.active] at h1
    rw [d.active] at h2
    exact mem_erase.mpr ⟨(mem_erase.mp h2).1,h1⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,d.member⟩),card_erase_of_mem u.member,
    w.paid.three] at hcard
  obtain ⟨hstock,hs⟩ := pure_stock w.paid (Z ∩ D)
  have hpc := card_le_card hs
  have hp := card_sdiff_add_card_inter (Z ∩ D) P
  have he := card_union_add_card_inter Z D
  have hsm := neighbour_submodular (eligible v C) Z D
  have hz := u.gap
  have hd := d.gap
  omega

variable {L : I → Finset I}

/-- The marked sponsor i's exterior is exactly the set of rows with
the same designated favourite. This is equality of labels, not values. -/
theorem Frame.exterior_iff (w : Frame v C P f seed)
    (loc : ∀ k ∈ P, Located v C P f seed k (L k)) (hi : i ∈ P) (r : I) :
    r ∉ L i ↔ f r = f i := by
  have hne (k : I) (hk : k ∈ P) (hr : r ∈ L k) : f r ≠ f k := by
    have ht := mem_image_of_mem f hr
    rw [(loc _ hk).top] at ht
    obtain ⟨a,ha,he⟩ := mem_image.mp ht
    exact fun hh => (mem_erase.mp ha).1 (w.inj (mem_of_mem_erase ha) hk (he.trans hh))
  refine ⟨fun hr => ?_,fun he hr => hne _ hi hr he⟩
  have hinside (k : I) (hk : k ∈ P) (hki : k ≠ i) : r ∈ L k := by
    have hc := w.cover (loc _ hk) (loc _ hi) hki
    exact (mem_union.mp (show r ∈ L k ∪ L i by rw [hc]; exact mem_univ _)).resolve_right hr
  obtain ⟨j,hj,hji⟩ := exists_mem_ne (show 1 < P.card by rw [w.paid.three]; decide) i
  have ht := mem_image_of_mem f (hinside j hj hji)
  rw [(loc _ hj).top] at ht
  obtain ⟨k,hk,he⟩ := mem_image.mp ht
  by_cases h : k = i
  · subst k
    exact he.symm
  exact False.elim (hne k (mem_of_mem_erase hk) (hinside k (mem_of_mem_erase hk) h) he.symm)

theorem Frame.top_labels (w : Frame v C P f seed)
    (loc : ∀ k ∈ P, Located v C P f seed k (L k)) (r : I) :
    ∃ i ∈ P, f r = f i := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by rw [w.paid.three]; decide)
  by_cases hr : r ∈ L i
  · have ht := mem_image_of_mem f hr
    rw [(loc _ hi).top] at ht
    obtain ⟨j,hj,he⟩ := mem_image.mp ht
    exact ⟨j,mem_of_mem_erase hj,he.symm⟩
  exact ⟨i,hi,(w.exterior_iff loc hi r).mp hr⟩

omit [Fintype I] in
theorem Located.no_external (u : Located v C P f seed i Z) (w : PaidThree v C P seed)
    {r k : I} {g : G} (hr : r ∉ Z) (hg : g ∈ seed r) (hk : k ∈ Z) :
    g ∉ eligible v C k := by
  intro hel
  have hu := mem_biUnion.mpr ⟨k,hk,hel⟩
  rw [← u.pure] at hu
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hu
  exact hr (w.unique _ _ _ he hg ▸ (mem_sdiff.mp ha).1)

omit [Fintype I] in
theorem Located.reject (u : Located v C P f seed i Z) (w : PaidThree v C P seed)
    {r k : I} {g : G} (hr : r ∉ Z) (hg : g ∈ seed r) (hn : g ∉ C) (hk : k ∈ Z) :
    ∃ x ∈ C, v k g < v k x := by
  by_contra h
  exact u.no_external w hr hg hk (mem_eligible.mpr ⟨hn,
    fun x hx => le_of_not_gt (fun hgt => h ⟨x,hx,hgt⟩)⟩)

/-- No additional eligible label enters any one of the three blocks. -/
theorem Frame.block_stock (w : Frame v C P f seed)
    (loc : ∀ k ∈ P, Located v C P f seed k (L k)) (hi : i ∈ P) :
    ((L i)ᶜ \ P).biUnion seed = (L i)ᶜ.biUnion (eligible v C) := by
  refine Subset.antisymm (pure_stock w.paid (L i)ᶜ).2 ?_
  intro g hg
  obtain ⟨r,hr,hel⟩ := mem_biUnion.mp hg
  have hn := (mem_eligible.mp hel).1
  obtain ⟨k,hk⟩ := w.paid.outside g hn
  have hkp : k ∉ P := fun h => hn ((w.paid.active _ h).2 hk)
  obtain ⟨j,hj,hkj⟩ := w.top_labels loc k
  have hjo := (w.exterior_iff loc hj k).mpr hkj
  have hro : r ∉ L j := fun ht => (loc _ hj).no_external w.paid hjo hk ht hel
  have hji := (w.exterior_iff loc hj r).mp hro
  have hri := (w.exterior_iff loc hi r).mp (mem_compl.mp hr)
  have he : j = i := w.inj hj hi (hji.symm.trans hri)
  subst j
  exact mem_biUnion.mpr ⟨k,mem_sdiff.mpr ⟨mem_compl.mpr hjo,hkp⟩,hk⟩

end EFXNPlusFive.ThreeTop
