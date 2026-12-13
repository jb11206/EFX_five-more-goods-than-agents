import EFXNPlusFive.ThreeTopTickets

/-!
# The three physical offers

A failed selector gives two complementary triples, one containing the
omitted row's mark.  Retain the actual strict comparisons at the sponsor
and the original pure receipts, not only membership of the labels.
-/

namespace EFXNPlusFive.ThreeTop
open Finset PaidFour TwoFlexibleReduction

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C A B Q R X : Finset G} {P Z : Finset I}
  {f b : I → G} {seed W : I → Finset G} {i j r : I} {cap : I → ℝ}
  {L : I → Finset I} {E : I → Finset G}

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem orient {g : G} (hr : g ∉ R) (ha : A.card = 3) (hb : B.card = 3)
    (hd : Disjoint A B) (hu : A ∪ B = insert g R) :
    ∃ X ⊆ R, X.card = 2 ∧
      ((A = insert g X ∧ B = R \ X) ∨ (B = insert g X ∧ A = R \ X)) := by
  have aux (Y T : Finset G) (hy : Y.card = 3) (h : Disjoint Y T)
      (heu : Y ∪ T = insert g R) (hg : g ∈ Y) :
      Y.erase g ⊆ R ∧ (Y.erase g).card = 2 ∧ Y = insert g (Y.erase g) ∧ T = R \ Y.erase g := by
    have him (x : G) : x ∈ Y ∪ T ↔ x ∈ insert g R := by rw [heu]
    refine ⟨fun x hx => (mem_insert.mp ((him x).mp
      (mem_union_left T (mem_of_mem_erase hx)))).resolve_left (mem_erase.mp hx).1,
      by rw [card_erase_of_mem hg,hy],(insert_erase hg).symm,?_⟩
    ext x
    constructor
    · intro hx
      have hn : x ∉ Y := fun he => disjoint_left.mp h he hx
      exact mem_sdiff.mpr ⟨(mem_insert.mp ((him x).mp (mem_union_right Y hx))).resolve_left
        (fun he => hn (he.symm ▸ hg)),fun he => hn (mem_of_mem_erase he)⟩
    intro hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    exact (mem_union.mp ((him x).mpr (mem_insert_of_mem hm))).resolve_left
      (fun he => hn (mem_erase.mpr ⟨fun e => hr (e ▸ hm),he⟩))
  have hg : g ∈ A ∪ B := by rw [hu]; exact mem_insert_self _ _
  rcases mem_union.mp hg with hh|hh
  · obtain ⟨hs,hc,he⟩ := aux _ _ ha hd hu hh
    exact ⟨_,hs,hc,Or.inl he⟩
  obtain ⟨hs,hc,he⟩ := aux _ _ hb hd.symm (by rw [union_comm,hu]) hh
  exact ⟨_,hs,hc,Or.inr he⟩

theorem Frame.low_split (w : Frame v C P f seed) (hi : i ∈ P) :
    C \ (P.erase i).image f = insert (f i) (C \ P.image f) := by
  have hmem := (w.six hi).2
  have he : P.image f = insert (f i) ((P.erase i).image f) := by
    rw [← image_insert,insert_erase hi]
  rw [he]
  ext g
  by_cases hg : g = f i
  · subst g
    exact iff_of_true hmem (mem_insert_self _ _)
  simp [hg]

/-- All price comparisons refer to the fixed top and pure labels.
The pure labels in the other two blocks are below the indicated top. -/
structure Witness (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (f : I → G) (seed : I → Finset G) (b : I → G)
    (i : I) (Z : Finset I) (X : Finset G) : Prop where
  located : Located v C P f seed i Z
  edge : X ⊆ C \ P.image f
  two : X.card = 2
  gain : v i (f i) < value v i (insert (f i) X) ∧
    v i (f i) < value v i ((C \ P.image f) \ X)
  other : ∀ r ∈ Z, value v r (insert (f i) X) < v r (f r) ∧
    value v r ((C \ P.image f) \ X) < v r (f r)
  pure : ∀ r ∉ Z, r ≠ i → value v r (insert (f i) X) ≤ v r (b r) ∧
    value v r ((C \ P.image f) \ X) ≤ v r (b r)

theorem Equipped.witness (e : Equipped v C P f seed b)
    (sel : ThreeTop.Selected v C P seed cap i W)
    (hc : TripleCaps v (C \ P.image f) cap) (hi : i ∈ P)
    (blk : Blocked v C f W Z A B) :
    ∃ X, Witness v C P f seed b i Z X := by
  obtain ⟨u,o⟩ := e.toFrame.located_selected sel hc hi blk (fun _ => e.blocked_pure blk)
  have hu := o.partition.trans (e.toFrame.low_split hi)
  have hn : f i ∉ C \ P.image f := fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ hi)
  obtain ⟨X,hs,hx,he⟩ := orient hn o.first o.second o.apart hu
  have ht := sel.legal.paid.paid i _ (e.mark i)
  have hp (r : I) (hr : r ∉ Z) (hri : r ≠ i) :
      value v r A ≤ v r (b r) ∧ value v r B ≤ v r (b r) := by
    have hnp : r ∉ P := fun h => hri (u.out_only h hr)
    simpa [(e.seats.pure _ hnp).2,value] using e.blocked_pure blk hr hnp
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨X,u,hs,hx,⟨ht.trans_lt o.gains.1,ht.trans_lt o.gains.2⟩,blk.low,hp⟩
  exact ⟨X,u,hs,hx,⟨ht.trans_lt o.gains.2,ht.trans_lt o.gains.1⟩,
    fun k hk => (blk.low k hk).symm,fun k hk hki => (hp k hk hki).symm⟩

/-- The simultaneous obstruction, retaining one common seed, one
physical edge per sponsor and the exact interior rows for each edge. -/
structure Scene (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (f : I → G) (seed : I → Finset G) (b : I → G)
    (L : I → Finset I) (E : I → Finset G) : Prop extends Equipped v C P f seed b where
  witness : ∀ i ∈ P, Witness v C P f seed b i (L i) (E i)

theorem Equipped.select_or_scene (e : Equipped v C P f seed b) :
    (∃ W, Legal v C P seed W ∧ ∀ Z A B, ¬ Blocked v C f W Z A B) ∨
    ∃ L E, Scene v C P f seed b L E := by
  classical
  obtain ⟨cap,F,hc,hs⟩ := select_three e.paid e.pair e.eight (fun k _ => e.mark k) e.inj
  by_cases hu : ∃ W, Legal v C P seed W ∧ ∀ Z A B, ¬ Blocked v C f W Z A B
  · exact Or.inl hu
  right
  have hex (i : I) : ∃ Z X, i ∈ P → Witness v C P f seed b i Z X := by
    by_cases hi : i ∈ P
    · have hn : ¬∀ Z A B, ¬ Blocked v C f (F i) Z A B :=
        fun h => hu ⟨F i,(hs i hi).legal,h⟩
      push Not at hn
      obtain ⟨Z,A,B,hb⟩ := hn
      obtain ⟨X,hx⟩ := e.witness (hs _ hi) hc hi hb
      exact ⟨Z,X,fun _ => hx⟩
    exact ⟨∅,∅,fun h => False.elim (hi h)⟩
  choose L E hw using hex
  exact ⟨L,E,e,hw⟩

theorem Scene.loc (s : Scene v C P f seed b L E) :
    ∀ k ∈ P, Located v C P f seed k (L k) :=
  fun _ h => (s.witness _ h).located

theorem Scene.exterior (s : Scene v C P f seed b L E) (hi : i ∈ P) (r : I) :
    r ∉ L i ↔ f r = f i := s.toFrame.exterior_iff s.loc hi r

theorem Scene.other_in (s : Scene v C P f seed b L E) (hi : i ∈ P) (hj : j ∈ P)
    (hne : i ≠ j) (hr : r ∉ L i) : r ∈ L j := by
  by_contra hn
  exact hne (s.inj hi hj (((s.exterior hi _).mp hr).symm.trans ((s.exterior hj _).mp hn)))

theorem Scene.distinct (s : Scene v C P f seed b L E) (hi : i ∈ P) (hj : j ∈ P)
    (hne : i ≠ j) : E i ≠ E j := by
  have hi' := (s.witness i hi).gain.2
  have hj' := ((s.witness j hj).other i (s.other_in hi hj hne (s.loc i hi).out)).2
  intro he
  rw [he] at hi'
  exact hi'.not_ge hj'.le

/-- One may release the sponsor's ticket by designating *any* row
in its own block as the recipient of a qualifying packet. Hall follows
directly by adjoining the other two blocks to a proposed violating set. -/
theorem Scene.release (s : Scene v C P f seed b L E) (hi : i ∈ P) (hr : r ∉ L i) :
    Matching.Seats (eligible v C) ((L i)ᶜ.erase r) (((L i)ᶜ \ P).biUnion seed) := by
  have hu := s.loc _ hi
  have hmem : r ∈ (L i)ᶜ := mem_compl.mpr hr
  have hm : Matching.MatchOn (eligible v C) ((L i)ᶜ.erase r) := by
    apply (Matching.hall_iff_matchOn _ _).mp
    intro Y hY
    have hdis : Disjoint Y (L i) := disjoint_left.mpr fun {_} h =>
      mem_compl.mp (mem_of_mem_erase (hY h))
    have hprop : Y ∪ L i ≠ univ := by
      intro he
      have hr' : r ∈ Y ∪ L i := by rw [he]; exact mem_univ _
      exact notMem_erase _ _ (hY ((mem_union.mp hr').resolve_right hr))
    have hb := s.proper _ hprop
    rw [card_union_of_disjoint hdis] at hb
    have hsub := Matching.neighbour_submodular (eligible v C) Y (L i)
    have hg := hu.gap
    omega
  apply hm.seats
  · rw [s.toFrame.block_stock s.loc hi]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have he : (L i)ᶜ ∩ P = {i} := by
    ext k
    exact ⟨fun h => mem_singleton.mpr (hu.out_only (mem_inter.mp h).2
      (mem_compl.mp (mem_inter.mp h).1)),
      fun h => by rw [mem_singleton.mp h]; exact mem_inter.mpr ⟨mem_compl.mpr hu.out,hi⟩⟩
  rw [(pure_stock s.paid (L i)ᶜ).1,card_erase_of_mem hmem]
  have hcard := card_sdiff_add_card_inter (L i)ᶜ P
  rw [he,card_singleton] at hcard
  omega

/-- A low four-set containing the exterior mark must have a pair
or triple meeting a floor in the other two blocks. If no deletion head
of the four-set reaches a floor, a direct four-plus-two-plus-two fills
the whole instance. -/
theorem Equipped.four_test (e : Equipped v C P f seed b)
    (u : Located v C P f seed i Z) (hQ : Q ⊆ C \ (P.erase i).image f)
    (hs : Q.card = 4) (hm : f i ∈ Q) :
    ∃ x ∈ Q, ∃ j ∈ Z, v j (f j) ≤ value v j (Q.erase x) := by
  classical
  by_contra hn
  have hhead (j : I) (hj : j ∈ Z) (x : G) (hx : x ∈ Q) :
      value v j (Q.erase x) ≤ v j (f j) :=
    le_of_not_ge (fun ht => hn ⟨x,hx,j,hj,ht⟩)
  have c := e.toFrame.cut e.seats u
  have hcard : (P.erase i).card = ((C \ (P.erase i).image f) \ Q).card := by
    rw [c.two,card_sdiff_of_subset hQ,(e.toFrame.six u.member).1,hs]
  have hpay (g : G) (hg : g ∈ C) : v i g ≤ value v i Q :=
    (e.top i g hg).trans (single_le_sum (fun x _ => e.nn i x) hm)
  obtain ⟨X,hx⟩ := c.toBase.dress e.nn (Subset.refl C) hQ c.hole hcard.le c.active c.paid hpay
  apply e.no
  refine exists_efx_of_bundles v X (hx.full hcard) hx.unique (hx.efx e.nn ?_)
  intro j hji x hq
  by_cases hj : j ∈ Z
  · exact (hhead _ hj _ hq).trans (e.seats.payment j _ (e.mark _))
  refine e.protect_triple u ((erase_subset _ _).trans hQ)
    (by rw [card_erase_of_mem hq,hs]) ?_ hj hji
  intro k hk y _
  exact (value_mono_of_nonnegative v e.nn k (erase_subset y (Q.erase x))).trans
    (hhead k hk _ hq)

end EFXNPlusFive.ThreeTop
