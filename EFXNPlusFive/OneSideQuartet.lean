import EFXNPlusFive.OneSideChoice

/-!
# The first demanded triple on the one-sided route

Hall for the pure labels augmented by row tops need not hold on A.
Instead, a failed quartet search misses part of A, either because an
occupied active body in A is reached or because the quartet itself is
funded there. This also works after moving the vacancy.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops VacantMenu
open EFXNPlusFive.FreeHole (Chosen Qualified Inventory)
open EFXNPlusFive.Early (Initial322 core)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C : Finset G} {f : I → G} {h : G} {t : I}
    {A P Q Z : Finset I} {W X : I → Finset G}

structure SideRank (v : I → G → ℝ) (C : Finset G) (A : Finset I) (f : I → G)
    (h : G) : Prop where
  cut : Cut (eligible v C) f A h
  tops : Tops v C f
  mixed : 2 ≤ (univ.image f).card
  proper : ∀ Z : Finset I, Z ≠ univ → Z.card ≤ (Z.biUnion (eligible v C)).card + 2

namespace SideRank
variable (d : SideRank v C A f h)
include d

theorem disjoint : Disjoint (univ.biUnion (eligible v C)) (univ.image f) := by
  apply disjoint_left.mpr
  intro g hg hf
  obtain ⟨i,_,rfl⟩ := mem_image.mp hf
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hg
  exact (mem_eligible.mp hj).1 (d.tops.mem _)

/-- This is local to sets missing some of A. An application with Z
containing A would not be justified. -/
theorem augment (hm : ¬ A ⊆ Z) : MatchOn (withTop (eligible v C) f) Z := by
  apply (hall_iff_matchOn _ _).mp
  intro Y hy
  have hmiss : ¬ A ⊆ Y := fun he => hm (he.trans hy)
  have hne : Y ≠ univ := by rintro rfl; exact hmiss (subset_univ _)
  have hp := d.proper Y hne
  rw [neighbours_withTop,card_union_of_disjoint
    (Disjoint.mono (biUnion_subset_biUnion_of_subset_left _ (subset_univ Y))
      (image_mono f (subset_univ Y)) d.disjoint)]
  by_cases h0 : Y = ∅
  · simp [h0]
  have hpos := card_pos.mpr ((nonempty_iff_ne_empty.mpr h0).image f)
  by_contra! hbad
  have hmix := d.mixed
  exact hmiss (d.cut.contains_of_fewer_tops (Z := Y) (by omega) (by omega))

/-- The guarded quartet completes at any external vacancy, or at any
later vacancy where it covers the active floor inside A. -/
theorem complete (x : Inventory C t Q X) (hv : ∀ i g, 0 ≤ v i g)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ value v i (X t))
    (hpaid : ∀ i, i ≠ t → Covers v C (X t) i (X i))
    (ha : t ∉ A ∨ ∃ i ∈ A, ∀ g ∈ C, v i g ≤ value v i (X t)) :
    ∃ m : OwnerMap I G, IsEFX v m := by
  by_contra no
  obtain ⟨Z,side,hc⟩ := x.side hv no hw hpaid
  have hclosed (i : I) (hi : i ∈ Z) (j : I)
      (h : ∀ g ∈ C, v i g ≤ value v i (X j)) : j ∈ Z.erase t := by
    rw [← side.exact]
    exact mem_biUnion.mpr ⟨i,hi,(mem_slots _ _).2 (hc i hi _ h)⟩
  have hp (i : I) (hi : i ≠ t) := (hpaid i hi).1
  obtain ⟨hgap,r,hr,hre,hZ,htop,e,hee,he⟩ :=
    x.active.split hv d.tops.mem d.tops.price (mem_insert_self _ _) side.hole hp hclosed
      (d.proper Z side.proper)
  have hrp := (mem_insert.mp hre).resolve_left (mem_erase.mp hr).1
  have hep := (mem_insert.mp hee).resolve_left (fun hh => he (hh.symm ▸ side.hole))
  have hm : ¬ A ⊆ Z := by
    intro hsub
    rcases ha with ht | ⟨i,hi,hg⟩
    · have held : Held v C t Q X := ⟨x.two,x.hole,x.bare,hp,x.unique⟩
      exact he (hsub ((held.inside d.cut ht).1 hep))
    · exact notMem_erase _ _ (hclosed i (hsub hi) t hg)
  obtain ⟨hsub,hcount,hsafe⟩ := x.active.pool (mem_insert_self _ _) hp hclosed hr he hee hZ
    (x.pair _ hrp).1 (x.pair _ hep).1
  let T := Z.biUnion (eligible v C)
  have hdis : Disjoint T (X r) := by
    apply disjoint_left.mpr
    intro g hg hgr
    obtain ⟨j,_,he⟩ := mem_biUnion.mp hg
    exact (mem_eligible.mp he).1 ((x.pair _ hrp).2 hgr)
  have hseat : Seats (withTop (eligible v C) f) Z (T ∪ X r) := by
    apply (d.augment hm).seats
    · rw [neighbours_withTop]
      exact union_subset subset_union_left (htop.trans subset_union_right)
    · rw [card_union_of_disjoint hdis,(x.pair _ hrp).1]
      exact hgap
  have hin : Filled v C (X t) Z ((insert e (Z.erase t)).biUnion X) := by
    apply pair_fill hv d.tops.mem d.tops.price hseat hsub _ subset_union_left _ hc
    · omega
    · intro j D hd g hg
      exact hd.1 g (hsafe hg)
  have hout := side.release e (fun hm => he (mem_erase.mp hm).2)
  have heq : univ \ insert e (Z.erase t) = (univ \ Z.erase t).erase e := by
    ext i
    simp
  apply no
  apply x.glue hv hin
  rwa [heq]

theorem wanted (x : Qualified v C W t Q X) (w : PaidThree v C P W)
    (hv : ∀ i g, 0 ≤ v i g) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (ha : t ∉ A ∨ ∃ i ∈ A, ∀ g ∈ C, v i g ≤ value v i (X t)) :
    ∃ i, i ≠ t ∧ ∃ g ∈ X t, value v i (X i) < value v i ((X t).erase g) := by
  by_contra hn
  apply no
  apply d.complete x.toInventory hv x.witness _ ha
  intro i hi
  exact ⟨fun g hg => (w.paid i g hg).trans (x.floor i hi),fun g hg =>
    le_of_not_gt (fun hl => hn ⟨i,hi,g,hg,hl⟩)⟩

end SideRank

/-- The first maximisation uses pairs only. The second one retains
these prices off t. All the following data refer to these same maps. -/
structure SideStart (v : I → G → ℝ) (C : Finset G) (f : I → G)
    (A : Finset I) (h : G) (P : Finset I) (W : I → Finset G)
    (t : I) (Q : Finset I) (X : I → Finset G) : Prop where
  rank : SideRank v C A f h
  old : Cap222 v C (C \ univ.image f) P W
  other : f t ≠ h
  outside : t ∉ A
  choice : Chosen v C W t Q X
  held : Held v C t Q X
  inside : Q ⊆ A ∧ (A \ Q).biUnion X = A.biUnion (eligible v C)
  low : ∃ i ∈ A, i ∈ Q ∧ h ∉ X i ∧ FundedPair v C i (X i)
  wanted : ∃ i, i ≠ t ∧ ∃ g ∈ X t, value v i (X i) < value v i ((X t).erase g)

theorem Cut.start (c : Cut (eligible v C) f A h)
    (hv : ∀ i g, 0 ≤ v i g) (top : Tops v C f) (h8 : C.card = 8)
    (no : ¬∃ a, IsEFX v a) (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (w : Cap222 v C (C \ univ.image f) P W) (ht : f t ≠ h) :
    ∃ Q X, SideStart v C f A h P W t Q X := by
  obtain ⟨a,ha⟩ := c.nonempty
  have hm : 2 ≤ (univ.image f).card :=
    one_lt_card.mpr ⟨f t,mem_image_of_mem _ (mem_univ _),h,
      mem_image.mpr ⟨a,mem_univ _,c.top a ha⟩,ht⟩
  have ho : t ∉ A := fun hh => ht (c.top t hh)
  have d : SideRank v C A f h := ⟨c,top,hm,w.proper hv h8 no no4⟩
  obtain ⟨Q,X,u⟩ := w.choose_at hv h8 no no4 t
  have hx := held_of_qualified u.toQualified w.paid
  exact ⟨Q,X,d,w,ht,ho,u,hx,hx.inside c ho,hx.located c ho u.pair,
    d.wanted u.toQualified w.paid hv no (Or.inl ho)⟩

/-- The actual initial 322 rank branch, with an arbitrary noncentral
vacancy available after the constrained pair choice. -/
theorem proper_start {D : Finset I} {rank : I → ℕ} {B : I → Finset G}
    (w : Initial322 v rank B)
    (hv : ∀ i g, 0 ≤ v i g) (hn : ¬∃ a, IsEFX v a)
    (hn4 : ¬∃ C' P' B', PaidFour v C' P' B') (top : Tops v (core B) f)
    (mixed : 2 ≤ (univ.image f).card)
    (hd : D ⊂ univ) (hh : (D.image f).card = 1)
    (hg : D.card = (D.biUnion (eligible v (core B))).card + 2) :
    ∃ A ⊆ D, ∃ h P W, (∃ t, f t ≠ h) ∧
      ∀ t, f t ≠ h → ∃ Q X, SideStart v (core B) f A h P W t Q X := by
  obtain ⟨A,hs,h,c⟩ := cut_of_initial w hv hn hn4 hd hh hg
  have hf := proper_one_sided w hv hn hn4 top mixed hd hh hg
  obtain ⟨P,W,hw⟩ := hf.choose (core B \ univ.image f)
  refine ⟨A,hs,h,P,W,?_,fun _ ht => c.start hv top w.eight hn hn4 hw ht⟩
  by_contra! hn'
  have hsub : univ.image f ⊆ {h} := image_subset_iff.mpr (fun i _ => mem_singleton.mpr (hn' i))
  have := card_le_card hsub
  rw [card_singleton] at this
  omega

#print axioms SideRank.augment
#print axioms SideRank.complete
#print axioms Cut.start
#print axioms proper_start
end EFXNPlusFive.OneSide
