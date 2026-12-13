import EFXNPlusFive.ThreeTopOrder

/-! # The unified three-block completion -/

namespace EFXNPlusFive.ThreeTop
open Finset TwoFlexibleReduction

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {p : I → ℝ} {C : Finset G} {P : Finset I}
  {f b : I → G} {seed : I → Finset G} {i j k r w : I}
  {L : I → Finset I} {E : I → Finset G} {x y z : G}

/-- The last block must cover one mixed head in addition to its
floor. Its incumbent can stay, or use the physical path to w. -/
theorem Scene.last (s : Scene v C P f seed b L E)
    (u : Duel P E i j k x y z) (hno : ¬ BareDemand v b L k {f j,y})
    (hw : w ∈ block L k) (hwant : value v w {f j,y} ≤ value v w {f k,f i})
    (floor : ∀ r g, g ∈ C → v r g ≤ p r)
    (price : ∀ r ∈ block L k, p r = max (v r (f r)) (value v r {f j,y})) :
    Service v p False C (block L k) (stock L P seed k ∪ {f k,f i}) 1 := by
  have hp (r : I) (hr : r ∈ block L k) (hne : r ≠ k) : p r ≤ v r (b r) := by
    rw [price _ hr]
    exact max_le (s.seats.payment r _ (s.mark r)) (le_of_not_gt (fun h => hno ⟨r,hr,hne,h⟩))
  have hpair : p w ≤ value v w {f k,f i} := by
    rw [price _ hw,(s.exterior u.third _).mp (mem_compl.mp hw)]
    exact max_le (single_le_sum (fun g _ => s.nn w g) (mem_insert_self _ _)) hwant
  by_cases h : w = k
  · subst w
    exact s.two u.third floor hpair (s.mark i) hp
  obtain ⟨d,m⟩ := s.toEquipped.moves (s.loc _ u.third) (mem_compl.mp hw) h
  have c := s.toFrame.cut s.seats (s.loc _ u.third)
  have hki : f k ≠ f i := fun h => u.ik (s.inj u.first u.third h.symm)
  have hsub : ({f k,f i} : Finset G) ⊆ C :=
    insert_subset (s.mark k) (singleton_subset_iff.mpr (s.mark i))
  apply (s.moved u.third hw m).serve
    (Service.pair s.nn hpair (card_pair hki) hsub floor) hsub _
    (fun r => (s.nn r (f r)).trans (floor r _ (s.mark r))) (fun hn => False.elim hn)
  intro r hr hrw
  by_cases hrk : r = k
  · subst r
    rw [price _ hr]
    apply max_le (m.base.paid k (Ne.symm h) _ (s.mark k))
    have hy := (s.pads u).2.1
    have hy' : y ∈ C \ (P.erase k).image f := by
      rw [s.toFrame.low_split u.third]; exact mem_insert_of_mem hy
    have hq : ({f k,y} : Finset G) ⊆ C \ (P.erase k).image f :=
      insert_subset (s.toFrame.six u.third).2 (singleton_subset_iff.mpr hy')
    apply le_trans _ (c.protect_first s.nn (s.toFrame.six u.third).1 s.no4 m h hq
      (card_pair (low_ne_mark hy u.third)))
    rw [pair_val v k (low_ne_mark hy u.second),pair_val v k (low_ne_mark hy u.third)]
    exact add_le_add (s.top _ _ (s.mark _)) le_rfl
  exact (hp _ hr hrk).trans (m.gain _ hrw hrk)

/-- Every observer pays the pad pair. The only case needing the
strict loose-offer comparison is the original sponsor i. -/
theorem Scene.pad_price (s : Scene v C P f seed b L E)
    (u : Duel P E i j k x y z) (floor : ∀ r g, g ∈ C → v r g ≤ p r)
    (pure : ∀ r ∈ block L i, r ≠ i → p r = v r (b r)) :
    ∀ r, value v r {x,y} ≤ p r := by
  intro r
  have hsub : ({x,y} : Finset G) ⊆ insert (f i) (E i) := by rw [u.left]; exact subset_insert _ _
  have hm := value_mono_of_nonnegative v s.nn r hsub
  by_cases hr : r ∈ L i
  · exact hm.trans (((s.witness _ u.first).other _ hr).1.le.trans (floor r _ (s.mark r)))
  by_cases he : r = i
  · subst r
    have h := ((s.witness _ u.second).other i
      (s.other_in u.first u.second u.ij (s.loc _ u.first).out)).1
    rw [u.right] at h
    apply le_trans (b := value v i {x,z})
    · rw [pair_val v i u.xy,pair_val v i u.xz]
      exact add_le_add le_rfl (s.first_compare u).le
    exact (value_mono_of_nonnegative v s.nn i (subset_insert _ _)).trans
      (h.le.trans (floor i _ (s.mark i)))
  rw [pure _ (mem_compl.mpr hr) he]
  exact hm.trans ((s.witness _ u.first).pure _ hr he).1

/-- All non-atomic external bills of the one-ticket operation. -/
theorem Scene.mixed_prices (s : Scene v C P f seed b L E)
    (u : Duel P E i j k x y z) (floor : ∀ r g, g ∈ C → v r g ≤ p r)
    (pure : ∀ r ∈ block L i, r ≠ i → p r = v r (b r))
    (price : ∀ r ∈ block L k, p r = max (v r (f r)) (value v r {f j,y})) :
    ∀ r ∈ L j, value v r {f j,x} ≤ p r ∧ value v r {f j,y} ≤ p r := by
  intro r hr
  have ht := ((s.witness _ u.second).other _ hr).1.le.trans (floor r _ (s.mark r))
  rw [u.right] at ht
  refine ⟨(value_mono_of_nonnegative v s.nn r
    (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (by simp)))).trans ht,?_⟩
  rcases s.place u.toTrio.cycle.cycle hr with hk|hi
  · rw [price _ hk]; exact le_max_right _ _
  by_cases h : r = i
  · subst r
    obtain ⟨_,hy,hz⟩ := s.pads u
    apply le_trans (b := value v i {f j,z})
    · rw [pair_val v i (low_ne_mark hy u.second),pair_val v i (low_ne_mark hz u.second)]
      exact add_le_add le_rfl (s.first_compare u).le
    exact (value_mono_of_nonnegative v s.nn i
      (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (by simp)))).trans ht
  rw [pure r hi h]
  exact s.guarded_mark u.first u.second hi h (by rw [u.left]; simp)

/-- Partition of all eight physical labels in the chosen order. -/
theorem Scene.distribute (s : Scene v C P f seed b L E)
    (u : Duel P E i j k x y z) :
    let T := (C \ P.image f) \ E i
    let J := ({f j,x,y} : Finset G)
    let K := ({f k,f i} : Finset G)
    T ⊆ C ∧ J ⊆ C ∧ K ⊆ C ∧ Disjoint T J ∧ Disjoint T K ∧ Disjoint J K ∧ T ∪ J ∪ K = C := by
  dsimp only
  obtain ⟨hx,hy,_⟩ := s.pads u
  have hout (r : I) (hr : r ∈ P) : f r ∉ (C \ P.image f) \ E i :=
    fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_image_of_mem _ hr)
  have hxy : x ∉ (C \ P.image f) \ E i := fun h => (mem_sdiff.mp h).2 (by rw [u.left]; simp)
  have hyx : y ∉ (C \ P.image f) \ E i := fun h => (mem_sdiff.mp h).2 (by rw [u.left]; simp)
  have hij : f i ≠ f j := fun h => u.ij (s.inj u.first u.second h)
  have hkj : f k ≠ f j := fun h => u.jk (s.inj u.second u.third h.symm)
  refine ⟨sdiff_subset.trans sdiff_subset,insert_subset (s.mark j)
    (insert_subset (mem_sdiff.mp hx).1 (singleton_subset_iff.mpr (mem_sdiff.mp hy).1)),
    insert_subset (s.mark k) (singleton_subset_iff.mpr (s.mark i)),?_,?_,?_,?_⟩
  · simp [disjoint_insert_right,hout j u.second,hxy,hyx]
  · simp [disjoint_insert_right,hout k u.third,hout i u.first]
  · simp [disjoint_insert_right,hij,hkj,low_ne_mark hx u.third,low_ne_mark hy u.third,
      low_ne_mark hx u.first,low_ne_mark hy u.first]
  have he := sdiff_union_of_subset (s.witness _ u.first).edge
  calc
    _ = ((C \ P.image f) \ E i ∪ E i) ∪ {f i,f j,f k} := by
      rw [u.left]
      ext g
      simp only [mem_union,mem_insert,mem_singleton]; tauto
    _ = C := by rw [he,s.labels_partition u.toTrio]

/-- Impossible to have simultaneous obstructions at all three marked
selectors. The first block takes its loose triple, the second uses the
independent ticket, and the last takes the two remaining marks. -/
theorem Scene.impossible (s : Scene v C P f seed b L E) : False := by
  obtain ⟨i,j,k,x,y,z,u,hno,w,hw,hwant⟩ := s.orient
  let p (r : I) := if r ∈ block L k then max (v r (f r)) (value v r {f j,y})
    else if r ∈ block L i ∧ r ≠ i then v r (b r) else v r (f r)
  have hfloor (r : I) (g : G) (hg : g ∈ C) : v r g ≤ p r := by
    unfold p
    split
    · exact le_max_of_le_left (s.top _ _ hg)
    split
    · exact s.seats.payment _ _ hg
    exact s.top _ _ hg
  have hprice (r : I) (hr : r ∈ block L k) :
      p r = max (v r (f r)) (value v r {f j,y}) := ite_eq_left hr
  have hnc (r : I) (hr : r ∈ block L i) : r ∉ block L k :=
    disjoint_left.mp (s.disjoint_rows u.first u.third u.ik) hr
  have hpure (r : I) (hr : r ∈ block L i) (hne : r ≠ i) : p r = v r (b r) := by
    unfold p; rw [ite_eq_right (hnc _ hr),ite_eq_left (And.intro hr hne)]
  have hi : p i ≤ v i (f i) := by
    unfold p; rw [ite_eq_right (hnc _ (s.member u.first)),ite_eq_right (fun h => h.2 rfl)]
  have hinner (r : I) (hr : r ∈ block L j) : p r ≤ v r (f r) := by
    have hk := disjoint_left.mp (s.disjoint_rows u.second u.third u.jk) hr
    have hi' := disjoint_left.mp (s.disjoint_rows u.second u.first u.ij.symm) hr
    unfold p; rw [ite_eq_right hk,ite_eq_right (fun h => hi' h.1)]
  have si := s.offered u.first hfloor hi hpure (Or.inr rfl)
  obtain ⟨hx,hy,_⟩ := s.pads u
  have sj := s.one_ticket u.second hx hy u.xy hfloor hinner (s.pad_price u hfloor hpure)
    (s.mixed_prices u hfloor hpure hprice)
  have sk := s.last u hno hw hwant hfloor hprice
  obtain ⟨ht,hj,hk,htj,htk,hjk,hfull⟩ := s.distribute u
  exact s.combine u.toTrio si sj sk ht hj hk htj htk hjk
    (fun hn => False.elim hn) (fun _ => hfull)

/-- Capped choice on fixed active rows, with all pure labels unchanged
from the preliminary acyclic assignment. -/
theorem Equipped.choose_unblocked (e : Equipped v C P f seed b) :
    ∃ W, Legal v C P seed W ∧ ∀ Z A B, ¬ Blocked v C f W Z A B := by
  rcases e.select_or_scene with h|⟨L,E,sc⟩
  · exact h
  exact False.elim sc.impossible

end EFXNPlusFive.ThreeTop
