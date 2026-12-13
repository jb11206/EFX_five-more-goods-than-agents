import EFXNPlusFive.ThreeTopOffers

/-!
# Ordering the final two tickets

This argument treats a star and a triangle simultaneously. In the
notation Eᵢ={x,y}, Eⱼ={x,z}, a request for i+z at a pure row of K
forces z outside Eₖ, hence x inside and y outside. Thus the same
requester buys y+z, and can be given k+i to absorb j+y.
-/

namespace EFXNPlusFive.ThreeTop
open Finset TwoFlexibleReduction

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {p : I → ℝ} {C Q T U : Finset G} {P : Finset I}
  {f b d : I → G} {seed : I → Finset G} {i j k r t w : I}
  {L : I → Finset I} {E : I → Finset G} {x y z : G}

structure Duel (P : Finset I) (E : I → Finset G) (i j k : I) (x y z : G) :
    Prop extends Trio P i j k where
  left : E i = {x,y}
  right : E j = {x,z}
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem Duel.reverse (u : Duel P E i j k x y z) : Duel P E j i k x z y :=
  ⟨u.toTrio.swap,u.right,u.left,u.xz,u.xy,u.yz.symm⟩

theorem Scene.choose_duel (s : Scene v C P f seed b L E) :
    ∃ i j k x y z, Duel P E i j k x y z := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by rw [s.paid.three]; decide)
  obtain ⟨j,hj,hji⟩ := exists_mem_ne (show 1 < P.card by rw [s.paid.three]; decide) i
  obtain ⟨k,hu⟩ := s.trio_of hi hj hji.symm
  obtain ⟨x,hxi,hxj⟩ := not_disjoint_iff.mp (s.cross hi hj hji.symm)
  obtain ⟨y,hxy,he⟩ := pair_from (s.witness _ hi).two hxi
  obtain ⟨z,hxz,hh⟩ := pair_from (s.witness _ hj).two hxj
  exact ⟨i,j,k,x,y,z,hu,he,hh,hxy,hxz,fun h =>
    s.distinct hi hj hji.symm (by rw [he,hh,h])⟩

theorem Scene.pads (s : Scene v C P f seed b L E) (u : Duel P E i j k x y z) :
    x ∈ C \ P.image f ∧ y ∈ C \ P.image f ∧ z ∈ C \ P.image f := by
  have hx := (s.witness _ u.first).edge
  have hz := (s.witness _ u.second).edge
  rw [u.left] at hx
  rw [u.right] at hz
  exact ⟨hx (by simp),hx (by simp),hz (by simp)⟩

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem low_ne_mark (hx : x ∈ C \ P.image f) (hi : i ∈ P) : f i ≠ x :=
  fun h => (mem_sdiff.mp hx).2 (h ▸ mem_image_of_mem f hi)

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem pair_val (v : I → G → ℝ) (r : I) (h : x ≠ y) :
    value v r {x,y} = v r x + v r y := by
  rw [value,sum_insert (by simpa using h),sum_singleton]

theorem Scene.first_compare (s : Scene v C P f seed b L E) (u : Duel P E i j k x y z) :
    v i y < v i z := by
  have hu (a : I) (ha : a ∈ P) :
      value v i ((C \ P.image f) \ E a) + value v i (E a) = value v i (C \ P.image f) := by
    unfold value
    exact sum_sdiff (s.witness _ ha).edge
  have h := (s.witness _ u.first).gain.2
  have h' := ((s.witness _ u.second).other i
    (s.other_in u.first u.second u.ij (s.loc _ u.first).out)).2
  have he : value v i (E i) < value v i (E j) := by linarith only [h,h',hu _ u.first,hu _ u.second]
  rw [u.left,u.right,pair_val v i u.xy,pair_val v i u.xz] at he
  exact lt_of_add_lt_add_left he

/-- A pure row buys any marked pair using a pad of its own offer. -/
theorem Scene.guarded_mark (s : Scene v C P f seed b L E)
    (hi : i ∈ P) (hj : j ∈ P) (hr : r ∈ block L i) (hne : r ≠ i) (hy : y ∈ E i) :
    value v r {f j,y} ≤ v r (b r) := by
  have h := (s.witness _ hi).edge hy
  have ht := s.top r _ (s.mark j)
  rw [(s.exterior hi _).mp (mem_compl.mp hr)] at ht
  apply le_trans _ ((s.witness _ hi).pure _ (mem_compl.mp hr) hne).1
  apply le_trans (b := value v r {f i,y})
  · rw [pair_val v r (low_ne_mark h hj),pair_val v r (low_ne_mark h hi)]
    exact add_le_add_left ht _
  exact value_mono_of_nonnegative v s.nn r
    (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hy)))

/-- Opposite request gives a physical alternative recipient, even if
the original row cannot cover the remaining mixed head. -/
theorem Scene.claimant (s : Scene v C P f seed b L E) (u : Duel P E i j k x y z)
    (h : BareDemand v b L k {f i,z}) :
    ∃ w ∈ block L k, value v w {f j,y} ≤ value v w {f k,f i} := by
  obtain ⟨w,hw,hwk,hgt⟩ := h
  have hnz : z ∉ E k := fun hz =>
    hgt.not_ge (s.guarded_mark u.third u.first hw hwk hz)
  have hx : x ∈ E k := by
    obtain ⟨a,ha,hk⟩ := not_disjoint_iff.mp (s.cross u.second u.third u.jk)
    rw [u.right] at ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hk
    exact False.elim (hnz (mem_singleton.mp ha ▸ hk))
  have hny : y ∉ E k := by
    intro hy
    have he : E i = E k := by
      rw [u.left]
      exact eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
        (by rw [(s.witness _ u.third).two,card_pair u.xy])
    exact s.distinct u.first u.third u.ik he
  obtain ⟨_,hy,hz⟩ := s.pads u
  have hsub : ({y,z} : Finset G) ⊆ (C \ P.image f) \ E k :=
    insert_subset (mem_sdiff.mpr ⟨hy,hny⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hz,hnz⟩))
  have ht := (value_mono_of_nonnegative v s.nn w hsub).trans
    ((s.witness _ u.third).pure _ (mem_compl.mp hw) hwk).2
  have hki : f k ≠ f i := fun he => u.ik (s.inj u.first u.third he.symm)
  have hkj := s.top w _ (s.mark j)
  rw [(s.exterior u.third _).mp (mem_compl.mp hw)] at hkj
  rw [pair_val v w u.yz] at ht
  rw [pair_val v w (low_ne_mark hz u.first)] at hgt
  refine ⟨w,hw,?_⟩
  rw [pair_val v w (low_ne_mark hy u.second),pair_val v w hki]
  exact add_le_add hkj (lt_of_add_lt_add_right (ht.trans_lt hgt)).le

theorem Scene.direct_recipient (s : Scene v C P f seed b L E) (u : Duel P E i j k x y z)
    (h : v k y ≤ v k z) :
    ∃ w ∈ block L k, value v w {f j,y} ≤ value v w {f k,f i} := by
  obtain ⟨_,hy,hz⟩ := s.pads u
  have ht := ((s.witness _ u.second).other k
    (s.other_in u.third u.second u.jk.symm (s.loc _ u.third).out)).1
  rw [u.right] at ht
  refine ⟨k,s.member u.third,?_⟩
  apply le_trans (b := value v k {f j,z})
  · rw [pair_val v k (low_ne_mark hy u.second),pair_val v k (low_ne_mark hz u.second)]
    exact add_le_add le_rfl h
  exact (value_mono_of_nonnegative v s.nn k (show ({f j,z} : Finset G) ⊆
    {f j,x,z} from insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (by simp)))).trans
      (ht.le.trans (single_le_sum (fun g _ => s.nn k g) (mem_insert_self _ _)))

theorem Scene.orient (s : Scene v C P f seed b L E) :
    ∃ i j k x y z, Duel P E i j k x y z ∧ ¬ BareDemand v b L k {f j,y} ∧
      ∃ w ∈ block L k, value v w {f j,y} ≤ value v w {f k,f i} := by
  obtain ⟨i,j,k,x,y,z,u⟩ := s.choose_duel
  obtain ⟨_,hy,hz⟩ := s.pads u
  by_cases h : BareDemand v b L k {f i,z}
  · exact ⟨i,j,k,x,y,z,u,s.no_both u.toTrio hz hy u.yz.symm h,s.claimant u h⟩
  by_cases h' : BareDemand v b L k {f j,y}
  · exact ⟨j,i,k,x,z,y,u.reverse,h,s.claimant u.reverse h'⟩
  rcases le_total (v k y) (v k z) with hle|hle
  · exact ⟨i,j,k,x,y,z,u,h',s.direct_recipient u hle⟩
  exact ⟨j,i,k,x,z,y,u.reverse,h,s.direct_recipient u.reverse hle⟩

end EFXNPlusFive.ThreeTop
