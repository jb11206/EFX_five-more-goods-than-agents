import EFXNPlusFive.ExteriorUse
import EFXNPlusFive.TwoTops
import EFXNPlusFive.Quartet

/-!
# From a protected triple or one physical release to global confinement

The first step is shared by the two terminals. In the triple case the
complement of the triple is cheap. In the bare case a single priced
release produces a cheap four-set, by remounting the interior tickets.
An exterior-funded pair inside that four-set then forces every supported
interior pair to meet it. A second, disjoint exterior pair forces the
other incidence. All statements use the original labelled prices.
-/
namespace EFXNPlusFive.Support

open Finset Matching TwoTops

variable {I G : Type*} [DecidableEq G]

/-- Pair support uses the price of a particular row, not just an order. -/
def Funded (v : I → G → ℝ) (f : I → G) (D : Finset I) (P : Finset G) : Prop :=
  ∃ i ∈ D, v i (f i) ≤ value v i P

/-- No two-element subset of R meets an interior row's actual floor. -/
def Cheap (v : I → G → ℝ) (f : I → G) (D : Finset I) (R : Finset G) : Prop :=
  ∀ P ⊆ R, P.card = 2 → ¬ Funded v f D P

variable [Fintype I] [Fintype G] [DecidableEq I]

/-- The cut carries its paid starting inventory and a genuine minimal
Hall failure. It does not assume support confinement or nonexistence. -/
structure Cut (v : I → G → ℝ) (C : Finset G) (f : I → G)
    (h g : G) (D : Finset I) : Prop where
  nn : ∀ i x, 0 ≤ v i x
  excess : Fintype.card G = Fintype.card I + 5
  start : ∃ A B, PaidFour v C A B
  chosen : ∀ i, f i ∈ C ∧ ∀ x ∈ C, v i x ≤ v i (f i)
  tops : univ.image f = {h,g}
  ne : h ≠ g
  localTops : D.image f = {h,g}
  block : Block (PaidFour.eligible v C) f univ D

/-- Two distinct physical low pairs with exterior funding witnesses. -/
structure Outside (v : I → G → ℝ) (f : I → G) (D : Finset I)
    (U X Y : Finset G) : Prop where
  xsub : X ⊆ U
  ysub : Y ⊆ U
  xc : X.card = 2
  yc : Y.card = 2
  apart : Disjoint X Y
  xfund : Funded v f Dᶜ X
  yfund : Funded v f Dᶜ Y

variable {v : I → G → ℝ} {C : Finset G} {f : I → G} {h g : G} {D : Finset I}
  {U X Y P T R : Finset G}

omit [Fintype G] [DecidableEq G] in
theorem Outside.swap (w : Outside v f D U X Y) : Outside v f D U Y X :=
  ⟨w.ysub, w.xsub, w.yc, w.xc, w.apart.symm, w.yfund, w.xfund⟩

namespace Cut

variable (c : Cut v C f h g D)
include c

omit [DecidableEq I] in
theorem inC : ({h,g} : Finset G) ⊆ C := by
  rw [← c.tops]
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact (c.chosen i).1

omit [DecidableEq I] in
theorem hc : h ∈ C := c.inC (mem_insert_self _ _)
omit [DecidableEq I] in
theorem gc : g ∈ C := c.inC (mem_insert_of_mem (mem_singleton_self _))

omit [DecidableEq I] in
theorem seven : (C \ {h,g}).card = 7 := by
  obtain ⟨A,B,paid⟩ := c.start
  rw [card_sdiff_of_subset c.inC, paid.card_active c.excess, card_pair c.ne]

omit [DecidableEq I] in
theorem price (i : I) : v i (f i) = max (v i h) (v i g) := by
  apply le_antisymm
  · have hf : f i ∈ ({h,g} : Finset G) := by
      rw [← c.tops]
      exact mem_image_of_mem _ (mem_univ _)
    rcases mem_insert.mp hf with he|he
    · rw [he]; exact le_max_left _ _
    · rw [mem_singleton.mp he]; exact le_max_right _ _
  exact max_le ((c.chosen i).2 h c.hc) ((c.chosen i).2 g c.gc)

omit [DecidableEq I] in
theorem image :
    D.biUnion (withTop (PaidFour.eligible v C) f) =
      D.biUnion (PaidFour.eligible v C) ∪ {h,g} := by
  rw [neighbours_withTop, c.localTops]

omit [DecidableEq I] in
theorem ticket_pay (i : I) (z : G)
    (hz : z ∈ withTop (PaidFour.eligible v C) f i) : v i (f i) ≤ v i z := by
  rcases mem_insert.mp hz with he|he
  · rw [he]
  exact (PaidFour.mem_eligible.mp he).2 _ (c.chosen i).1

omit [DecidableEq I] in
theorem ticket_low_disjoint :
    Disjoint (D.biUnion (withTop (PaidFour.eligible v C) f)) (C \ {h,g}) := by
  rw [c.image]
  apply disjoint_left.mpr
  intro x hx hu
  obtain ⟨hxc, hxn⟩ := mem_sdiff.mp hu
  obtain ⟨i,_,he⟩ := mem_biUnion.mp ((mem_union.mp hx).resolve_right hxn)
  exact (PaidFour.mem_eligible.mp he).1 hxc

/-- The exterior principle forces every funded interior pair to touch
any protected triple containing a funded exterior pair. -/
theorem touch (no : ¬ ∃ a : OwnerMap I G, IsEFX v a)
    (hp : P ⊆ C \ {h,g}) (pc : P.card = 2) (pf : Funded v f D P)
    (ht : T ⊆ C \ {h,g}) (tc : T.card = 3) (htc : Cheap v f D T)
    (hx : X ⊆ T) (xc : X.card = 2) (xf : Funded v f Dᶜ X) :
    ¬ Disjoint P T := by
  intro hdis
  obtain ⟨A,B,paid⟩ := c.start
  obtain ⟨r, hr, he⟩ := xf
  apply no
  refine Exterior.one_pair_of_minimal_cut paid c.nn c.excess
    (fun i => v i (f i)) (fun i => (c.chosen i).2) h g c.hc c.gc c.ne
    (fun i => ⟨f i,(c.chosen i).1,le_rfl⟩)
    _ c.ticket_pay D c.image c.block.short c.block.minimal P T hp ht pc tc hdis
    pf ⟨X, hx, xc, r, mem_compl.mp hr, he⟩ ?_
  intro i hi E hs hc
  exact le_of_not_gt fun hgt => htc E hs hc ⟨i, hi, hgt.le⟩

/-- A four-set has two spare choices beyond its supported pair X.
At least one is disjoint from any supported pair avoiding X, as otherwise
that entire second pair would be inside the cheap four-set. -/
theorem hit (no : ¬ ∃ a : OwnerMap I G, IsEFX v a)
    (hr : R ⊆ C \ {h,g}) (rc : R.card = 4) (cheap : Cheap v f D R)
    (hx : X ⊆ R) (xc : X.card = 2) (xf : Funded v f Dᶜ X)
    (hp : P ⊆ C \ {h,g}) (pc : P.card = 2) (pf : Funded v f D P) :
    ¬ Disjoint P X := by
  intro hdis
  have htwo : (R \ X).card = 2 := by rw [card_sdiff_of_subset hx,rc,xc]
  have hn : ¬ R \ X ⊆ P := by
    intro hs
    have he : R \ X = P := eq_of_subset_of_card_le hs (by rw [pc, htwo])
    exact cheap P (he ▸ sdiff_subset) pc pf
  obtain ⟨z,hz,hzp⟩ := not_subset.mp hn
  obtain ⟨hzr,hzx⟩ := mem_sdiff.mp hz
  have htr := insert_subset hzr hx
  apply c.touch no hp pc pf (htr.trans hr) (by rw [card_insert_of_notMem hzx, xc])
    (fun E hs => cheap E (hs.trans htr)) (subset_insert z X) xc xf
  apply disjoint_left.mpr
  intro u hu hut
  rcases mem_insert.mp hut with rfl|hu'
  · exact hzp hu
  exact disjoint_left.mp hdis hu hu'

/-- Common confinement lemma for both terminal types. -/
theorem local_quartet (no : ¬ ∃ a : OwnerMap I G, IsEFX v a)
    (w : Outside v f D (C \ {h,g}) X Y)
    (hr : R ⊆ C \ {h,g}) (rc : R.card = 4) (cheap : Cheap v f D R)
    (hx : X ⊆ R) (hy : Disjoint Y R)
    (hp : P ⊆ C \ {h,g}) (pc : P.card = 2) (pf : Funded v f D P) :
    P ⊆ X ∪ Y := by
  have hx' := c.hit no hr rc cheap hx w.xc w.xfund hp pc pf
  let W := Y ∪ (R \ X)
  have hw : W ⊆ C \ {h,g} := union_subset w.ysub (sdiff_subset.trans hr)
  have hwc : W.card = 4 := by
    unfold W
    rw [card_union_of_disjoint (Disjoint.mono_right sdiff_subset hy),
      card_sdiff_of_subset hx, rc, w.xc, w.yc]
  have hd : Disjoint W X := by
    apply disjoint_left.mpr
    intro z hz hzx
    rcases mem_union.mp hz with hzy|hzr
    · exact disjoint_left.mp w.apart hzx hzy
    exact (mem_sdiff.mp hzr).2 hzx
  have hwcheap : Cheap v f D W := by
    intro E he ec ef
    exact c.hit no hr rc cheap hx w.xc w.xfund (he.trans hw) ec ef
      (Disjoint.mono_left he hd)
  have hy' := c.hit no hw hwc hwcheap subset_union_left w.yc w.yfund hp pc pf
  obtain ⟨x, hxp, hxx⟩ := not_disjoint_iff.mp hx'
  obtain ⟨y, hyp, hyy⟩ := not_disjoint_iff.mp hy'
  have hxy : x ≠ y := fun e => disjoint_left.mp w.apart hxx (e.symm ▸ hyy)
  have heq : ({x,y} : Finset G) = P := eq_of_subset_of_card_le
    (insert_subset hxp (singleton_subset_iff.mpr hyp)) (by rw [pc,card_pair hxy])
  rw [← heq]
  exact insert_subset (mem_union_left _ hxx) (singleton_subset_iff.mpr (mem_union_right _ hyy))

/-- In the unused-triple terminal, Y lies in the four-set U − T,
which is cheap by the one-pair exit on the original T itself. -/
theorem triple_local (no : ¬ ∃ a : OwnerMap I G, IsEFX v a)
    (w : Outside v f D (C \ {h,g}) X Y)
    (ht : T ⊆ C \ {h,g}) (tc : T.card = 3) (htc : Cheap v f D T)
    (hx : X ⊆ T) (hy : Disjoint Y T)
    (hp : P ⊆ C \ {h,g}) (pc : P.card = 2) (pf : Funded v f D P) :
    P ⊆ X ∪ Y := by
  let R := (C \ {h,g}) \ T
  have rc : R.card = 4 := by
    unfold R
    rw [card_sdiff_of_subset ht,c.seven,tc]
  have cheap : Cheap v f D R := by
    intro E he ec ef
    apply c.touch no (he.trans sdiff_subset) ec ef ht tc htc hx w.xc w.xfund
    exact disjoint_left.mpr fun _ hu => (mem_sdiff.mp (he hu)).2
  have hyr : Y ⊆ R := fun _ hz => mem_sdiff.mpr ⟨w.ysub hz,disjoint_left.mp hy hz⟩
  have hxr : Disjoint X R := disjoint_right.mpr fun _ hz hzx => (mem_sdiff.mp hz).2 (hx hzx)
  rw [union_comm]
  exact c.local_quartet no w.swap sdiff_subset rc cheap hyr hxr hp pc pf



/-- A second, distinct failure must cover the complement of this one.
Only the first block's two labels and the proper pure bound are needed:
the intersection is Hall-feasible by minimality. -/
theorem blocks_cover (no : ¬ ∃ a : OwnerMap I G, IsEFX v a) {D' : Finset I}
    (b : Block (PaidFour.eligible v C) f univ D') (hne : D ≠ D') :
    D ∪ D' = univ := by
  obtain ⟨A,B,paid⟩ := c.start
  let N := PaidFour.eligible v C
  let M := withTop N f
  have hsmall : D ∩ D' ⊂ D := by
    refine ⟨inter_subset_left, ?_⟩
    intro h
    have hdd : D ⊆ D' := h.trans inter_subset_right
    have hlt : D ⊂ D' := ⟨hdd, fun h' => hne (Subset.antisymm hdd h')⟩
    exact (not_lt_of_ge (b.minimal D hlt)) c.block.short
  have h1 : (D.biUnion M).card < D.card := c.block.short
  have h2 : (D'.biUnion M).card < D'.card := b.short
  have h3 : (D ∩ D').card ≤ ((D ∩ D').biUnion M).card := c.block.minimal _ hsmall
  have h4 := neighbour_submodular M D D'
  have h5 := card_union_add_card_inter D D'
  have h6 : ((D ∪ D').biUnion N ∪ {h,g}) ⊆ (D ∪ D').biUnion M := by
    unfold M
    rw [neighbours_withTop]
    exact union_subset_union (Subset.refl _) (c.localTops ▸ image_mono f subset_union_left)
  have h7 : Disjoint ((D ∪ D').biUnion N) ({h,g} : Finset G) := by
    apply disjoint_left.mpr
    intro x hx hxs
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (PaidFour.mem_eligible.mp hi).1 (c.inC hxs)
  have h8 := card_le_card h6
  rw [card_union_of_disjoint h7, card_pair c.ne] at h8
  by_contra hn
  have h9 : (D ∪ D').card ≤ ((D ∪ D').biUnion N).card + 3 :=
    paid.proper_defect_three c.nn c.excess no hn
  omega

omit c [Fintype G] [Fintype I] [DecidableEq I] in
/-- A supported edge meeting both disjoint pairs is contained in their union. -/
private theorem two_hits {E X' Y' K : Finset G} (ec : E.card = 2) (ha : Disjoint X' Y')
    (hx : X' ⊆ K) (hy : Y' ⊆ K) (hex : ¬ Disjoint E X') (hey : ¬ Disjoint E Y') :
    E ⊆ K := by
  obtain ⟨x,hxE,hxx⟩ := not_disjoint_iff.mp hex
  obtain ⟨y,hyE,hyy⟩ := not_disjoint_iff.mp hey
  have hxy : x ≠ y := fun he => disjoint_left.mp ha hxx (he.symm ▸ hyy)
  have he : ({x,y} : Finset G) = E :=
    eq_of_subset_of_card_le (insert_subset hxE (singleton_subset_iff.mpr hyE))
      (by rw [ec,card_pair hxy])
  rw [← he]
  exact insert_subset (hx hxx) (singleton_subset_iff.mpr (hy hyy))

/-- Two disjoint exterior witnesses from a second vacancy suffice to turn
local confinement into global confinement. -/
theorem global_quartet (no : ¬ ∃ a : OwnerMap I G, IsEFX v a)
    {K : Finset G} (kc : K.card ≤ 4)
    (localBound : ∀ E ⊆ C \ {h,g}, E.card = 2 → Funded v f D E → E ⊆ K)
    {D' : Finset I} (b : Block (PaidFour.eligible v C) f univ D')
    (hne : D ≠ D') (w : Outside v f D' (C \ {h,g}) X Y)
    (i : I) (E : Finset G) (he : E ⊆ C \ {h,g}) (ec : E.card = 2)
    (ef : max (v i h) (v i g) ≤ value v i E) : E ⊆ K := by
  have hcov := c.blocks_cover no b hne
  have hs : D'ᶜ ⊆ D := by
    intro j hj
    have hu : j ∈ D ∪ D' := by rw [hcov]; exact mem_univ j
    exact (mem_union.mp hu).resolve_right (mem_compl.mp hj)
  have transfer (P : Finset G) (hf : Funded v f D'ᶜ P) : Funded v f D P := by
    obtain ⟨r,hr,hrf⟩ := hf
    exact ⟨r, hs hr, hrf⟩
  have hx := localBound X w.xsub w.xc (transfer X w.xfund)
  have hy := localBound Y w.ysub w.yc (transfer Y w.yfund)
  rw [← c.price i] at ef
  by_contra hbad
  have hi : i ∉ D := fun hid => hbad (localBound E he ec ⟨i,hid,ef⟩)
  have hw : ∃ z ∈ C \ {h,g}, z ∉ K ∪ E := by
    apply not_subset.mp
    intro hsub
    have hc := (card_le_card hsub).trans (card_union_le K E)
    rw [c.seven, ec] at hc
    omega
  obtain ⟨z,hz,hout⟩ := hw
  have hzK : z ∉ K := fun h' => hout (mem_union_left _ h')
  have hzE : z ∉ E := fun h' => hout (mem_union_right _ h')
  have ht := insert_subset hz he
  have tc : (insert z E).card = 3 := by rw [card_insert_of_notMem hzE,ec]
  have cheap : Cheap v f D (insert z E) := by
    intro J hj jc jf
    have hjk := localBound J (hj.trans ht) jc jf
    have hje : J ⊆ E := by
      intro y hy'
      exact (mem_insert.mp (hj hy')).resolve_left (fun e => hzK (e ▸ hjk hy'))
    have hje' := eq_of_subset_of_card_le hje (by rw [ec,jc])
    exact hbad (hje' ▸ hjk)
  have hits (P : Finset G) (hp : P ⊆ C \ {h,g}) (pc : P.card = 2)
      (pf : Funded v f D'ᶜ P) (hk : P ⊆ K) : ¬ Disjoint E P := by
    intro hd
    apply c.touch no hp pc (transfer P pf) ht tc cheap (subset_insert z E) ec
      ⟨i,mem_compl.mpr hi,ef⟩
    apply disjoint_left.mpr
    intro x hxp hxt
    rcases mem_insert.mp hxt with rfl|hxe
    · exact hzK (hk hxp)
    exact disjoint_left.mp hd hxe hxp
  exact hbad (two_hits ec w.apart hx hy
    (hits X w.xsub w.xc w.xfund hx) (hits Y w.ysub w.yc w.yfund hy))

/-- Link the global support bound directly to the checked physical
quartet endpoint. The spare comes from the original paid placement. -/
theorem of_local_quartet
    {K : Finset G} (kc : K.card ≤ 4)
    (localBound : (¬ ∃ a : OwnerMap I G, IsEFX v a) →
      ∀ E ⊆ C \ {h,g}, E.card = 2 → Funded v f D E → E ⊆ K)
    {D' : Finset I} (b : Block (PaidFour.eligible v C) f univ D')
    (hne : D ≠ D') (w : Outside v f D' (C \ {h,g}) X Y) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  classical
  by_contra no
  obtain ⟨A,B,paid⟩ := c.start
  obtain ⟨z,⟨hz,free⟩,hzuniq⟩ := paid.exists_spare c.excess
  have cover (x : G) (hx : x ≠ z) : ∃ i, x ∈ B i := by
    by_contra hh
    have hfree (i : I) : x ∉ B i := fun h' => hh ⟨i,h'⟩
    have hxc : x ∈ C := by
      by_contra hnx
      exact hh (paid.outside x hnx)
    exact hx (hzuniq x ⟨hxc,hfree⟩)
  apply no
  exact Quartet.paid_four_quartet_sets v c.nn C K h g z B A c.ne c.hc c.gc
    (fun i x hx => (c.chosen i).2 x hx |>.trans_eq (c.price i))
    kc (c.global_quartet no kc (localBound no) b hne w)
    paid.four hz paid.pair paid.bare free cover paid.unique paid.paid

/-- Complete the unused-triple terminal including the second cut and
the reserve, without leaving a quartet-completion premise. -/
theorem triple_exit
    (w : Outside v f D (C \ {h,g}) X Y)
    (ht : T ⊆ C \ {h,g}) (tc : T.card = 3) (htc : Cheap v f D T)
    (hx : X ⊆ T) (hy : Disjoint Y T)
    {D' : Finset I} {X' Y' : Finset G} (b : Block (PaidFour.eligible v C) f univ D')
    (hne : D ≠ D') (w' : Outside v f D' (C \ {h,g}) X' Y') :
    ∃ a : OwnerMap I G, IsEFX v a := by
  have kc : (X ∪ Y).card ≤ 4 := by rw [card_union_of_disjoint w.apart,w.xc,w.yc]
  exact c.of_local_quartet kc (fun no _ => c.triple_local no w ht tc htc hx hy) b hne w'

end Cut

/-- Exact exterior inventory after releasing just one of the reached pairs.
The other reached pair may have moved intact. All new guards are actual
physical deletion prices, including deletion of a label worth zero. -/
structure Remount (v : I → G → ℝ) (C : Finset G) (f : I → G) (D : Finset I)
    (R : Finset G) (Q : I → Finset G) : Prop where
  stock : ∀ z, (∃ i ∉ D, z ∈ Q i) ↔
    z ∉ D.biUnion (withTop (PaidFour.eligible v C) f) ∧ z ∉ R
  unique : ∀ i ∉ D, ∀ j ∉ D, ∀ z, z ∈ Q i → z ∈ Q j → i = j
  paid : ∀ i ∉ D, ∀ z ∈ C, v i z ≤ value v i (Q i)
  heads : ∀ i j, j ∉ D → ∀ z ∈ Q j, value v i ((Q j).erase z) ≤
    if i ∈ D then v i (f i) else value v i (Q i)

namespace Cut
variable (c : Cut v C f h g D)
include c

/-- Mount one supported interior pair, pad h and g with the two remaining
goods of R and keep every exterior receipt. No particular row is assumed
to own either top ticket until the actual matching is chosen. -/
theorem remount_exit {Q : I → Finset G}
    (q : Remount v C f D R Q) (hr : R ⊆ C \ {h,g}) (rc : R.card = 4)
    (hp : P ⊆ R) (pc : P.card = 2) (pf : Funded v f D P) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  obtain ⟨p, hpD, ppay⟩ := pf
  let M := withTop (PaidFour.eligible v C) f
  let A := D.biUnion M
  have hh : h ∈ A := by
    unfold A M
    rw [c.image]
    exact mem_union_right _ (mem_insert_self _ _)
  have hg : g ∈ A := by
    unfold A M
    rw [c.image]
    exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  have ha : Disjoint A R := Disjoint.mono_right hr c.ticket_low_disjoint
  have hne {x y : G} (hx : x ∈ A) (hy : y ∈ R) : x ≠ y :=
    fun e => disjoint_left.mp ha hx (e.symm ▸ hy)
  have hseat : Seats M (D.erase p) A :=
    Exterior.interior_seats_of_minimal _ D p hpD c.block.short c.block.minimal
  obtain ⟨d,ds,dc,di⟩ := Exterior.read_seats hseat h
  have htwo : (R \ P).card = 2 := by rw [card_sdiff_of_subset hp,rc,pc]
  obtain ⟨a,b,ab,pads⟩ := card_eq_two.mp htwo
  have ar := mem_sdiff.mp (show a ∈ R \ P by rw [pads]; simp)
  have br := mem_sdiff.mp (show b ∈ R \ P by rw [pads]; simp)
  let B (i : I) := if i ∈ D then
    (if i = p then P else Exterior.ticket h g a b (d i)) else Q i
  have bp : B p = P := by simp [B, hpD]
  have bd (i : I) (hi : i ∈ D.erase p) : B i = Exterior.ticket h g a b (d i) := by
    simp [B,(mem_erase.mp hi).1,(mem_erase.mp hi).2]
  have bo (i : I) (hi : i ∉ D) : B i = Q i := ite_eq_right hi
  have use_ticket (z : G) (hz : z ∈ A) (y : G)
      (hy : y ∈ Exterior.ticket h g a b z) : ∃ i, y ∈ B i := by
    obtain ⟨i,hi,he⟩ := dc z hz
    exact ⟨i,by rwa [bd i hi,he]⟩
  have cover (z : G) : ∃ i, z ∈ B i := by
    by_cases hz : z ∈ A
    · exact use_ticket z hz z ((Exterior.mem_ticket c.ne).mpr (.inl rfl))
    by_cases hzr : z ∈ R
    · by_cases hzp : z ∈ P
      · exact ⟨p,bp.symm ▸ hzp⟩
      have hzab : z ∈ ({a,b} : Finset G) := pads ▸ mem_sdiff.mpr ⟨hzr,hzp⟩
      rcases mem_insert.mp hzab with hza|hzb
      · exact use_ticket h hh z ((Exterior.mem_ticket c.ne).mpr (.inr (.inl ⟨rfl,hza⟩)))
      exact use_ticket g hg z ((Exterior.mem_ticket c.ne).mpr
        (.inr (.inr ⟨rfl,mem_singleton.mp hzb⟩)))
    obtain ⟨i,hi,he⟩ := (q.stock z).mpr ⟨hz,hzr⟩
    exact ⟨i,by rwa [bo i hi]⟩
  let root (z : G) := if z = a then h else if z = b then g else z
  have ordinary (i : I) (hi : i ∈ D.erase p) (z : G) (hz : z ∈ B i) :
      (z ∈ A ∨ z ∈ R) ∧ z ∉ P ∧ root z = d i := by
    rw [bd i hi] at hz
    rcases (Exterior.mem_ticket c.ne).mp hz with rfl|⟨he,rfl⟩|⟨he,rfl⟩
    · have hm := (ds i hi).1
      exact ⟨.inl hm,fun e => disjoint_left.mp ha hm (hp e),
        by simp [root,hne hm ar.1,hne hm br.1]⟩
    · exact ⟨.inr ar.1,ar.2,by simp [root,he]⟩
    · exact ⟨.inr br.1,br.2,by simp [root,ab.symm,he]⟩
  have cross (i j : I) (hi : i ∈ D) (hj : j ∉ D) (z : G)
      (hzi : z ∈ B i) (hzj : z ∈ B j) : False := by
    rw [bo j hj] at hzj
    have hout := (q.stock z).mp ⟨j,hj,hzj⟩
    by_cases hip : i = p
    · rw [hip,bp] at hzi
      exact hout.2 (hp hzi)
    exact (ordinary i (mem_erase.mpr ⟨hip,hi⟩) z hzi).1.elim hout.1 hout.2
  have unique (i j : I) (z : G) (hi : z ∈ B i) (hj : z ∈ B j) : i = j := by
    by_cases hid : i ∈ D <;> by_cases hjd : j ∈ D
    · by_cases hip : i = p
      · rw [hip,bp] at hi
        by_cases hjp : j = p
        · exact hip.trans hjp.symm
        exact ((ordinary j (mem_erase.mpr ⟨hjp,hjd⟩) z hj).2.1 hi).elim
      have hie := mem_erase.mpr ⟨hip,hid⟩
      have hi' := ordinary i hie z hi
      by_cases hjp : j = p
      · rw [hjp,bp] at hj
        exact (hi'.2.1 hj).elim
      have hje := mem_erase.mpr ⟨hjp,hjd⟩
      exact di i hie j hje (hi'.2.2.symm.trans (ordinary j hje z hj).2.2)
    · exact (cross i j hid hjd z hi hj).elim
    · exact (cross j i hjd hid z hj hi).elim
    · rw [bo i hid] at hi
      rw [bo j hjd] at hj
      exact q.unique i hid j hjd z hi hj
  have paid (i : I) : v i (f i) ≤ value v i (B i) := by
    by_cases hi : i ∈ D
    · by_cases hip : i = p
      · rw [hip,bp]
        exact ppay
      have hie := mem_erase.mpr ⟨hip,hi⟩
      rw [bd i hie]
      exact (c.ticket_pay i _ (ds i hie).2).trans
        (single_le_sum (fun z _ => c.nn i z) ((Exterior.mem_ticket c.ne).mpr (.inl rfl)))
    rw [bo i hi]
    exact q.paid i hi _ (c.chosen i).1
  apply exists_efx_of_bundles v B cover unique
  intro i j z hz
  by_cases hj : j ∈ D
  · apply le_trans _ (paid i)
    have bound (y : G) (hy : y ∈ R) : v i y ≤ v i (f i) :=
      (c.chosen i).2 y (mem_sdiff.mp (hr hy)).1
    by_cases hjp : j = p
    · rw [hjp,bp] at hz ⊢
      exact Exterior.pair_head v (fun j => v j (f j)) P pc i
        (fun z hz => bound z (hp hz)) z hz
    have hje := mem_erase.mpr ⟨hjp,hj⟩
    rw [bd j hje] at hz ⊢
    exact Exterior.ticket_head v (fun j => v j (f j)) i h g a b _ z
      (hne hh ar.1) (hne hg br.1) (c.nn _ _) ((c.chosen i).2 h c.hc)
      ((c.chosen i).2 g c.gc) (bound a ar.1) (bound b br.1) hz
  rw [bo j hj] at hz ⊢
  have H := q.heads i j hj z hz
  by_cases hi : i ∈ D
  · rw [ite_eq_left hi] at H
    exact H.trans (paid i)
  rw [bo i hi]
  rwa [ite_eq_right hi] at H

/-- In the bare-release branch a single actual exterior release suffices.
A second release and the separate k-plus-h remount are not required. -/
theorem bare_exit {Q : I → Finset G}
    (w : Outside v f D (C \ {h,g}) X Y)
    (q : Remount v C f D R Q) (hr : R ⊆ C \ {h,g}) (rc : R.card = 4)
    (hx : X ⊆ R) (hy : Disjoint Y R)
    {D' : Finset I} {X' Y' : Finset G} (b : Block (PaidFour.eligible v C) f univ D')
    (hne : D ≠ D') (w' : Outside v f D' (C \ {h,g}) X' Y') :
    ∃ a : OwnerMap I G, IsEFX v a := by
  have kc : (X ∪ Y).card ≤ 4 := by rw [card_union_of_disjoint w.apart,w.xc,w.yc]
  apply c.of_local_quartet kc _ b hne w'
  intro no E he ec ef
  have cheap : Cheap v f D R :=
    fun _ hp pc pf => no (c.remount_exit q hr rc hp pc pf)
  exact c.local_quartet no w hr rc cheap hx hy he ec ef

end Cut

#print axioms Cut.triple_exit
#print axioms Cut.remount_exit
#print axioms Cut.bare_exit
end EFXNPlusFive.Support

