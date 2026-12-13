import EFXNPlusFive.ThreeTopMixed

/-!
# Seating the disputed offers

The active rows may receive their marked or their loose triple; the
unchanged pure occupants in that block pay the corresponding heads.
Disjoint marked edges would therefore give a full allocation.
-/

namespace EFXNPlusFive.ThreeTop
open Finset TwoFlexibleReduction

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {p : I → ℝ} {C Q T U : Finset G} {P : Finset I}
  {f b d : I → G} {seed : I → Finset G} {i j k r t w : I}
  {L : I → Finset I} {E : I → Finset G} {x y z : G}

theorem Scene.pure_packet (s : Scene v C P f seed b L E) (hi : i ∈ P)
    (floor : ∀ r g, g ∈ C → v r g ≤ p r)
    (hpay : p i ≤ value v i Q) (hQ : Q ⊆ C)
    (hprice : ∀ r ∈ block L i, r ≠ i → p r ≤ v r (b r))
    (head : ∀ r, r ≠ i → ∀ g ∈ Q, value v r (Q.erase g) ≤ p r) :
    Service v p False C (block L i) (stock L P seed i ∪ Q) 1 :=
  (s.original hi).serve (Service.packet s.nn hpay head (fun h => False.elim h))
    hQ hprice (fun r => (s.nn r _).trans (floor r _ (s.mark r))) (fun h => False.elim h)

theorem Scene.offered (s : Scene v C P f seed b L E) (hi : i ∈ P)
    (floor : ∀ r g, g ∈ C → v r g ≤ p r)
    (hcost : p i ≤ v i (f i)) (hprice : ∀ r ∈ block L i, r ≠ i → p r = v r (b r))
    (hq : Q = insert (f i) (E i) ∨ Q = (C \ P.image f) \ E i) :
    Service v p False C (block L i) (stock L P seed i ∪ Q) 1 := by
  have u := s.witness i hi
  have hsub : Q ⊆ C := by
    rcases hq with rfl | rfl
    · exact insert_subset (s.mark _) (u.edge.trans sdiff_subset)
    exact sdiff_subset.trans sdiff_subset
  have hg : v i (f i) < value v i Q := by
    rcases hq with rfl | rfl
    · exact u.gain.1
    exact u.gain.2
  apply s.pure_packet hi floor (hcost.trans hg.le) hsub (fun r hr h => (hprice r hr h).le)
  intro r hn g _
  apply (value_mono_of_nonnegative v s.nn r (erase_subset _ _)).trans
  by_cases hr : r ∈ L i
  · apply le_trans _ (floor r _ (s.mark r))
    rcases hq with rfl | rfl
    · exact (u.other _ hr).1.le
    exact (u.other _ hr).2.le
  rw [hprice _ (mem_compl.mpr hr) hn]
  rcases hq with rfl | rfl
  · exact (u.pure _ hr hn).1
  exact (u.pure _ hr hn).2

theorem Scene.two (s : Scene v C P f seed b L E) (hi : i ∈ P)
    (floor : ∀ r g, g ∈ C → v r g ≤ p r)
    (hpay : p i ≤ value v i {f i,x}) (hx : x ∈ C)
    (hprice : ∀ r ∈ block L i, r ≠ i → p r ≤ v r (b r)) :
    Service v p False C (block L i) (stock L P seed i ∪ {f i,x}) 1 := by
  apply s.pure_packet hi floor hpay (insert_subset (s.mark _) (singleton_subset_iff.mpr hx)) hprice
  intro r _
  exact pair_head (floor _ _ (s.mark i)) (floor _ _ hx) ((s.nn r x).trans (floor r x hx))

theorem Scene.labels_partition (s : Scene v C P f seed b L E) (u : Trio P i j k) :
    C \ P.image f ∪ {f i,f j,f k} = C := by
  have he : P = {i,j,k} := by
    ext r
    simp only [mem_insert,mem_singleton]
    exact ⟨u.all _,fun hh => by
      rcases hh with rfl|rfl|rfl
      · exact u.first
      · exact u.second
      exact u.third⟩
  have h : P.image f = {f i,f j,f k} := by rw [he,image_insert,image_insert,image_singleton]
  rw [← h]
  exact sdiff_union_of_subset (image_subset_iff.mpr (fun a _ => s.mark a))

theorem Scene.cross (s : Scene v C P f seed b L E) (hi : i ∈ P)
    (hj : j ∈ P) (hne : i ≠ j) : ¬ Disjoint (E i) (E j) := by
  intro hd
  obtain ⟨k,u⟩ := s.trio_of hi hj hne
  have hsize := residue_card s.eight s.paid.three (fun a _ => s.mark a) s.inj
  have hsub := union_subset (s.witness i hi).edge (s.witness j hj).edge
  have h1 : ((C \ P.image f) \ (E i ∪ E j)).card = 1 := by
    rw [card_sdiff_of_subset hsub,hsize,card_union_of_disjoint hd,(s.witness i hi).two,
      (s.witness j hj).two]
  obtain ⟨x,hx⟩ := card_eq_one.mp h1
  have hx' := mem_sdiff.mp (show x ∈ (C \ P.image f) \ (E i ∪ E j) by
    rw [hx]; exact mem_singleton_self _)
  have hm (a : I) (ha : a ∈ P) : f a ∉ C \ P.image f :=
    fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ ha)
  have havoid (a t : I) (ha : a ∈ P) (ht : t ∈ P) : f a ∉ E t :=
    fun h => hm a ha ((s.witness _ ht).edge h)
  have hdiff (a t : I) (ha : a ∈ P) (ht : t ∈ P) (h : a ≠ t) : f a ≠ f t :=
    fun hh => h (s.inj ha ht hh)
  let p (r : I) := if r ∈ P then v r (f r) else v r (b r)
  have hfl (r : I) (g : G) (hg : g ∈ C) : v r g ≤ p r := by
    unfold p; split
    · exact s.top _ _ hg
    exact s.seats.payment _ _ hg
  have hp (a : I) (ha : a ∈ P) : p a ≤ v a (f a) := le_of_eq (ite_eq_left ha)
  have hb (a : I) (ha : a ∈ P) (r : I) (hr : r ∈ block L a) (hn : r ≠ a) :
      p r = v r (b r) := ite_eq_right (s.barrier ha hr hn)
  have pi := s.offered hi hfl (hp i hi) (hb i hi) (Or.inl rfl)
  have pj := s.offered hj hfl (hp j hj) (hb j hj) (Or.inl rfl)
  have hxC := (mem_sdiff.mp hx'.1).1
  have pk := s.two u.third hfl
    ((hp k u.third).trans (single_le_sum (fun g _ => s.nn _ g) (mem_insert_self _ _)))
    hxC (fun _ h hn => (hb _ u.third _ h hn).le)
  have hxi : x ∉ E i := fun h => hx'.2 (mem_union_left _ h)
  have hxj : x ∉ E j := fun h => hx'.2 (mem_union_right _ h)
  have hix : f i ≠ x := fun h => hm i hi (h.symm ▸ hx'.1)
  have hjx : f j ≠ x := fun h => hm j hj (h.symm ▸ hx'.1)
  apply s.combine u pi pj pk (insert_subset (s.mark i) ((s.witness _ hi).edge.trans sdiff_subset))
    (insert_subset (s.mark j) ((s.witness _ hj).edge.trans sdiff_subset))
    (insert_subset (s.mark k) (singleton_subset_iff.mpr hxC))
  · simp only [disjoint_insert_left,disjoint_insert_right,mem_insert,not_or]
    exact ⟨⟨hdiff _ _ hj hi hne.symm,havoid _ _ hj hi⟩,havoid _ _ hi hj,hd⟩
  · simp only [disjoint_insert_right,disjoint_singleton_right,mem_insert,not_or]
    exact ⟨⟨hdiff _ _ u.third hi u.ik.symm,havoid _ _ u.third hi⟩,hix.symm,hxi⟩
  · simp only [disjoint_insert_right,disjoint_singleton_right,mem_insert,not_or]
    exact ⟨⟨hdiff _ _ u.third hj u.jk.symm,havoid _ _ u.third hj⟩,hjx.symm,hxj⟩
  · exact fun hh => False.elim hh
  intro _
  have he : C \ P.image f = {x} ∪ (E i ∪ E j) := by rw [← hx,sdiff_union_of_subset hsub]
  rw [← s.labels_partition u,he]
  ext g
  simp only [mem_insert,mem_singleton,mem_union]; tauto

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem pair_from (hc : Q.card = 2) (hx : x ∈ Q) :
    ∃ y, x ≠ y ∧ Q = {x,y} := by
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (Q.erase x).card = 1 by rw [card_erase_of_mem hx,hc])
  refine ⟨y,?_,?_⟩
  · exact (mem_erase.mp (show y ∈ Q.erase x by rw [hy]; exact mem_singleton_self _)).1.symm
  rw [← hy,insert_erase hx]

/-- The exhaustive remaining edge shapes: triangle or three-leaf star. -/
theorem Scene.shapes (s : Scene v C P f seed b L E) (u : Trio P i j k) :
    (∃ x y z, E i = {y,z} ∧ E j = {x,z} ∧ E k = {x,y}) ∨
      ∃ q x y z, E i = {q,x} ∧ E j = {q,y} ∧ E k = {q,z} := by
  obtain ⟨q,hqi,hqj⟩ := not_disjoint_iff.mp (s.cross u.first u.second u.ij)
  obtain ⟨a,_,ha⟩ := pair_from (s.witness _ u.first).two hqi
  obtain ⟨b,_,hb⟩ := pair_from (s.witness _ u.second).two hqj
  have hn : b ≠ a := fun h => s.distinct u.first u.second u.ij (by rw [ha,hb,h])
  by_cases hqk : q ∈ E k
  · obtain ⟨c,_,hc⟩ := pair_from (s.witness _ u.third).two hqk
    exact Or.inr ⟨q,a,b,c,ha,hb,hc⟩
  have hm (r : I) (hr : r ∈ P) (hne : r ≠ k) (g : G) (he : E r = {q,g}) : g ∈ E k := by
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (s.cross hr u.third hne)
    rw [he] at hx
    have hxg := mem_singleton.mp ((mem_insert.mp hx).resolve_left (fun h => hqk (h ▸ hx')))
    rwa [← hxg]
  have hk : E k = {b,a} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset (hm _ u.second u.jk b hb) (singleton_subset_iff.mpr (hm _ u.first u.ik a ha)))
    (by rw [(s.witness _ u.third).two,card_pair hn]))
  exact Or.inl ⟨b,a,q,ha.trans (pair_comm q a),hb.trans (pair_comm q b),hk⟩

end EFXNPlusFive.ThreeTop
