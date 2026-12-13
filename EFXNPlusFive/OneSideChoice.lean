import EFXNPlusFive.OneSideGeometry
import EFXNPlusFive.OneSideTerminal
import EFXNPlusFive.FlexibleFrontier

/-!
# The constrained paid-222 optimum and a prescribed free hole

The old map W is optimised only among three-pair placements on the
same active labels. Release a source and rotate the other packets to
place the free hole at any chosen t. The secondary maximisation keeps
the full uncapped W prices at every occupied row.
-/
namespace EFXNPlusFive.OneSide
open Finset Matching PaidFour TwoTops
open EFXNPlusFive.TwoFlexibleReduction (capped edge bare_wanted)
open EFXNPlusFive.FreeHole (Chosen Qualified Inventory)

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C L : Finset G} {f : I → G} {h : G} {t : I}
    {A P Q Z : Finset I} {W X : I → Finset G}

structure Cap222 (v : I → G → ℝ) (C L : Finset G) (P : Finset I)
    (W : I → Finset G) : Prop where
  paid : PaidThree v C P W
  pairs : ∀ i ∈ P, (W i).card = 2
  cap : ∀ {Q X}, PaidThree v C Q X → (∀ i ∈ Q, (X i).card = 2) →
    capped v L X ≤ capped v L W
  tie : ∀ {Q X}, PaidThree v C Q X → (∀ i ∈ Q, (X i).card = 2) →
    capped v L W ≤ capped v L X → (∑ i, value v i (X i)) ≤ ∑ i, value v i (W i)

omit [DecidableEq I] [DecidableEq G] in
theorem Foundation.choose (st : Foundation v C) (L : Finset G) :
    ∃ P W, Cap222 v C L P W := by
  classical
  let all := univ.filter (fun W => ∃ P, PaidThree v C P W ∧ ∀ i ∈ P, (W i).card = 2)
  obtain ⟨P,W,hw,hp⟩ := st
  have hne : all.Nonempty := ⟨W,mem_filter.mpr ⟨mem_univ _,P,hw,hp⟩⟩
  obtain ⟨D,hd,hmax⟩ := exists_max_image all (capped v L) hne
  let best := all.filter (fun X => capped v L D ≤ capped v L X)
  have hne' : best.Nonempty := ⟨D,mem_filter.mpr ⟨hd,le_rfl⟩⟩
  obtain ⟨X,hx,hsum⟩ := exists_max_image best (fun X => ∑ i, value v i (X i)) hne'
  obtain ⟨hm,hl⟩ := mem_filter.mp hx
  obtain ⟨Q,hq,hx2⟩ := (mem_filter.mp hm).2
  refine ⟨Q,X,hq,hx2,?_,?_⟩
  · intro R Y hy hy2
    exact (hmax Y (mem_filter.mpr ⟨mem_univ _,R,hy,hy2⟩)).trans hl
  · intro R Y hy hy2 hle
    exact hsum Y (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,R,hy,hy2⟩,hl.trans hle⟩)

namespace Cap222
variable (w : Cap222 v C L P W)
include w

omit [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem clear : Quartet.Clear (edge v W) := by
  apply Quartet.clear_of_no_rotation
  intro σ hσ hh
  have hgain (i : I) : value v i (W i) ≤ value v i (W (σ i)) := by
    rcases hσ i with he | h
    · rw [he]
    · exact le_of_lt h
  have hpaid := w.paid.permute σ hgain
  have hp (i) (hi : i ∈ P.map σ.symm.toEmbedding) : (W (σ i)).card = 2 := by
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    simpa using w.pairs j hj
  have hcap : capped v L W ≤ capped v L (fun i => W (σ i)) :=
    sum_le_sum (fun i _ => min_le_min_right _ (hgain i))
  obtain ⟨i,hi⟩ := hh
  exact (w.tie hpaid hp hcap).not_gt (sum_lt_sum (fun i _ => hgain i) ⟨i,mem_univ _,hi⟩)

omit [DecidableEq I] in
theorem proper (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ a, IsEFX v a) (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∀ Z : Finset I, Z ≠ univ → Z.card ≤ (Z.biUnion (eligible v C)).card + 2 := by
  classical
  have hd : (↑P : Set I).PairwiseDisjoint W :=
    fun _ _ _ _ hij => disjoint_left.mpr fun {_} hi hj => hij (w.paid.unique _ _ _ hi hj)
  have hc : (P.biUnion W).card ≤ 7 := by
    rw [card_biUnion hd,sum_eq_card_nsmul w.pairs,w.paid.three]
    decide
  obtain ⟨x,hx,hxn⟩ := loose_label h8 _ hc
  have hfree (i) : x ∉ W i := by
    intro hm
    by_cases hi : i ∈ P
    · exact hxn (mem_biUnion.mpr ⟨i,hi,hm⟩)
    obtain ⟨g,hg,he⟩ := w.paid.bare i hi
    rw [he,mem_singleton] at hm
    exact hg (hm ▸ hx)
  exact fun _ h => w.paid.proper_defect_two hv no no4 hx hfree (Or.inr w.pairs) h

/-- No restriction on the eventual vacancy. Even when its current
holder is bare, the route's first packet is paired and is released. -/
theorem choose_at (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ a, IsEFX v a) (no4 : ¬∃ D P' X, PaidFour v D P' X) (t : I) :
    ∃ Q X, Chosen v C W t Q X := by
  obtain ⟨r,hs,path⟩ := Quartet.source_path w.clear t
  have hr : r ∈ P := by
    by_contra hn
    obtain ⟨g,_,hg⟩ := w.paid.bare r hn
    obtain ⟨i,hi⟩ := bare_wanted w.paid hv h8 no no4 hg
    exact hs i hi
  obtain ⟨Y,u,_,he⟩ := FreeHole.release w.paid hv h8 hr (fun i hi _ => w.pairs i hi)
  obtain ⟨σ,hσ⟩ := Quartet.route w.clear path
  let Q := (P.erase r).map σ.symm.toEmbedding
  have hmem (i) : i ∈ Q ↔ σ i ∈ P.erase r := by
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      simpa using hj
    · intro hi
      exact mem_map.mpr ⟨σ i,hi,σ.symm_apply_apply _⟩
  have hne (i) (hi : i ≠ t) : σ i ≠ r :=
    fun h => hi (σ.injective (h.trans hσ.endslot.symm))
  have hu : Qualified v C W t Q (fun i => Y (σ i)) := by
    refine ⟨⟨by unfold Q; rw [card_map,u.two],?_,?_,fun i hi => u.pair _ ((hmem i).mp hi),
      fun i hi hn => u.bare _ (hne i hi) (fun hh => hn ((hmem i).mpr hh)),?_,?_⟩,?_,?_⟩
    · rw [hmem,hσ.endslot]; exact notMem_erase _ _
    · rw [hσ.endslot]; exact u.quartet
    · intro g
      obtain ⟨j,hj⟩ := u.cover g
      exact ⟨σ.symm j,by simpa using hj⟩
    · exact fun i j g hi hj => σ.injective (u.unique _ _ g hi hj)
    · rw [hσ.endslot]; exact u.witness
    · intro i hi
      rw [he _ (hne i hi)]
      rcases hσ.loose i hi with he' | hg
      · rw [he']
      · exact le_of_lt hg
  exact FreeHole.maximise hu

end Cap222

/-- Two C packets, all other occupied seats pure. The missing packet
at t need not have a prescribed value or size. -/
structure Held (v : I → G → ℝ) (C : Finset G) (t : I) (Q : Finset I)
    (X : I → Finset G) : Prop where
  two : Q.card = 2
  hole : t ∉ Q
  bare : ∀ i, i ≠ t → i ∉ Q → ∃ x ∉ C, X i = {x}
  paid : ∀ i, i ≠ t → ∀ g ∈ C, v i g ≤ value v i (X i)
  unique : ∀ i j g, g ∈ X i → g ∈ X j → i = j

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem held_of_qualified (x : Qualified v C W t Q X) (w : PaidThree v C P W) :
    Held v C t Q X :=
  ⟨x.two,x.hole,x.bare,fun i hi g hg => (w.paid i g hg).trans (x.floor i hi),x.unique⟩

namespace Held
variable (x : Held v C t Q X) (c : Cut (eligible v C) f A h)
include x c

/-- Both occupied active rows lie in A and every pure label available
there is physically seated inside A, not just matchable there. -/
theorem inside (ht : t ∉ A) :
    Q ⊆ A ∧ (A \ Q).biUnion X = A.biUnion (eligible v C) := by
  have hb (i) (hi : i ∈ A \ Q) :=
    x.bare i (fun e => ht (e ▸ (mem_sdiff.mp hi).1)) (mem_sdiff.mp hi).2
  have hs : (A \ Q).biUnion X ⊆ A.biUnion (eligible v C) := by
    intro g hg
    obtain ⟨i,hi,hgi⟩ := mem_biUnion.mp hg
    obtain ⟨b,hb,he⟩ := hb i hi
    rw [he,mem_singleton] at hgi
    subst g
    have ha := (mem_sdiff.mp hi).1
    refine mem_biUnion.mpr ⟨i,ha,mem_eligible.mpr ⟨hb,fun g hg => ?_⟩⟩
    simpa [he,value] using x.paid i (fun e => ht (e ▸ ha)) g hg
  have hd : (↑(A \ Q) : Set I).PairwiseDisjoint X :=
    fun _ _ _ _ hij => disjoint_left.mpr fun {_} hi hj => hij (x.unique _ _ _ hi hj)
  have hc : ((A \ Q).biUnion X).card = (A \ Q).card := by
    rw [card_biUnion hd,sum_eq_card_nsmul (b := 1)]
    · simp
    · intro i hi
      obtain ⟨g,_,he⟩ := hb i hi
      rw [he,card_singleton]
  have hsub : A ∩ Q ⊆ Q := inter_subset_right
  have hcnt := card_sdiff_add_card_inter A Q
  have h1 := card_le_card hs
  have h2 := card_le_card hsub
  have h3 := c.gap
  have h4 := x.two
  have he := eq_of_subset_of_card_le hsub (by omega)
  exact ⟨fun i hi => (mem_inter.mp (show i ∈ A ∩ Q by rwa [he])).1,
    eq_of_subset_of_card_le hs (by omega)⟩

theorem closed (ht : t ∉ A) {i j : I} (hi : i ∈ A) (hj : j ≠ t)
    (hp : ∀ g ∈ C, v i g ≤ value v i (X j)) : j ∈ A := by
  obtain ⟨hq,he⟩ := x.inside c ht
  by_cases hjq : j ∈ Q
  · exact hq hjq
  obtain ⟨b,hb,hx⟩ := x.bare j hj hjq
  have hm : b ∈ A.biUnion (eligible v C) :=
    mem_biUnion.mpr ⟨i,hi,mem_eligible.mpr ⟨hb,fun g hg => by
      simpa [hx,value] using hp g hg⟩⟩
  rw [← he] at hm
  obtain ⟨a,ha,hba⟩ := mem_biUnion.mp hm
  have haj := x.unique a j b hba (by rw [hx]; exact mem_singleton_self _)
  exact haj ▸ (mem_sdiff.mp ha).1

theorem located (ht : t ∉ A) (hp : ∀ i ∈ Q, (X i).card = 2 ∧ X i ⊆ C) :
    ∃ i ∈ A, i ∈ Q ∧ h ∉ X i ∧ FundedPair v C i (X i) := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp x.two
  have ex : ∃ i ∈ Q, h ∉ X i := by
    have ha : a ∈ Q := by simp [he]
    have hb : b ∈ Q := by simp [he]
    by_cases hh : h ∈ X a
    · exact ⟨b,hb,fun hm => hab (x.unique _ _ h hh hm)⟩
    · exact ⟨a,ha,hh⟩
  obtain ⟨i,hi,hh⟩ := ex
  exact ⟨i,(x.inside c ht).1 hi,hi,hh,(hp i hi).1,(hp i hi).2,
    x.paid i (fun e => x.hole (e ▸ hi))⟩

end Held

#print axioms Foundation.choose
#print axioms Cap222.choose_at
#print axioms Held.inside
#print axioms Held.closed
#print axioms Held.located
end EFXNPlusFive.OneSide
