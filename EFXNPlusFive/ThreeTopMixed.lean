import EFXNPlusFive.ThreeTopSingle

/-!
# Two simultaneous requests from the exterior block

Two requests for different tickets cannot use pads in the same loose
triple. A single low four-set test produces a qualifying packet avoiding
both pads. The real block seating then releases precisely the required
ticket, and the displaced first singleton is promoted, never copied.
-/

namespace EFXNPlusFive.ThreeTop
open Finset TwoFlexibleReduction

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {p : I → ℝ} {C Q T U : Finset G} {P : Finset I}
  {f b d : I → G} {seed : I → Finset G} {i j k r t w : I}
  {L : I → Finset I} {E : I → Finset G} {x y z : G}

abbrev low (C : Finset G) (P : Finset I) (f : I → G) (k : I) :=
  C \ (P.erase k).image f

omit [Fintype I] [Fintype G] in
theorem Trio.remaining (u : Trio P i j k) (f : I → G) :
    (P.erase k).image f = {f i,f j} := by
  have he : P.erase k = {i,j} := by
    ext r
    constructor
    · intro h
      obtain ⟨hn,hp⟩ := mem_erase.mp h
      rcases u.all r hp with he|he|he
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr he))
      exact False.elim (hn he)
    intro h
    rcases mem_insert.mp h with rfl|h
    · exact mem_erase.mpr ⟨u.ik,u.first⟩
    rw [mem_singleton.mp h]
    exact mem_erase.mpr ⟨u.jk,u.second⟩
  rw [he,image_insert,image_singleton]

theorem Scene.low_pair (s : Scene v C P f seed b L E) (u : Trio P i j k) :
    low C P f k ⊆ C ∧ f i ∉ low C P f k ∧ f j ∉ low C P f k ∧ f i ≠ f j ∧
    low C P f k ∪ {f i,f j} = C := by
  unfold low
  rw [u.remaining]
  refine ⟨sdiff_subset,by simp,by simp,fun he => u.ij (s.inj u.first u.second he),?_⟩
  exact sdiff_union_of_subset (insert_subset (s.mark i) (singleton_subset_iff.mpr (s.mark j)))

theorem Scene.place (s : Scene v C P f seed b L E) (u : Trio P i j k)
    (hr : r ∈ L k) : r ∈ block L i ∨ r ∈ block L j := by
  have hmem : r ∈ block L i ∪ block L j ∪ block L k := by
    rw [s.all_rows u]; exact mem_univ _
  exact mem_union.mp ((mem_union.mp hmem).resolve_right (fun h => mem_compl.mp h hr))

/-- The price on the two inner blocks is only the original floor.
The moved sponsor takes the first singleton. Every other exterior row
retains the old pure price, including the terminal claimant. -/
noncomputable def shiftPrice (v : I → G → ℝ) (f b d : I → G)
    (L : I → Finset I) (k r : I) : ℝ :=
  if r ∈ L k then v r (f r) else if r = k then v k (d k) else v r (b r)

theorem Scene.shift_floor (s : Scene v C P f seed b L E) (hk : k ∈ P)
    (hw : w ∈ block L k) (hwk : w ≠ k)
    (m : Move v C (low C P f k) seed (P.erase k) k w b d)
    (t : I) (g : G) (hg : g ∈ insert (d k) C) : v t g ≤ shiftPrice v f b d L k t := by
  have hcrew := s.moved hk hw m
  have hdk := (hcrew.bare _ (s.member hk) hwk.symm).1
  have hloc := s.loc _ hk
  by_cases ht : t ∈ L k
  · rw [shiftPrice,ite_eq_left ht]
    rcases mem_insert.mp hg with rfl|hm
    · have hm : d k ∈ stock L P seed k := by
        rw [← hcrew.supply]
        exact mem_image_of_mem _ (mem_erase.mpr ⟨hwk.symm,s.member hk⟩)
      obtain ⟨a,ha,he⟩ := mem_biUnion.mp hm
      obtain ⟨x,hx,hh⟩ := hloc.reject s.paid (mem_compl.mp (mem_sdiff.mp ha).1) he hdk ht
      exact hh.le.trans (s.top t x hx)
    exact s.top t g hm
  rw [shiftPrice,ite_eq_right ht]
  by_cases he : t = k
  · subst t
    rw [ite_eq_left rfl]
    rcases mem_insert.mp hg with rfl|hm
    · exact le_rfl
    exact m.base.paid k hwk.symm g hm
  rw [ite_eq_right he]
  rcases mem_insert.mp hg with rfl|hm
  · exact m.first _ he
  exact s.seats.payment _ _ hm

theorem Scene.shift_guard (s : Scene v C P f seed b L E) (hk : k ∈ P)
    (hwk : w ≠ k) (m : Move v C (low C P f k) seed (P.erase k) k w b d)
    (hQ : Q ⊆ low C P f k) (hsize : Q.card = 2 ∨ Q.card = 3)
    (hhead : ∀ t ∈ L k, ∀ g ∈ Q, value v t (Q.erase g) ≤ v t (f t))
    (t : I) (g : G) (hg : g ∈ Q) :
    value v t (Q.erase g) ≤ shiftPrice v f b d L k t := by
  by_cases ht : t ∈ L k
  · rw [shiftPrice,ite_eq_left ht]; exact hhead t ht g hg
  have hq := (erase_subset g Q).trans hQ
  rw [shiftPrice,ite_eq_right ht]
  have c := s.toFrame.cut s.seats (s.loc k hk)
  rcases hsize with h2|h3
  · obtain ⟨y,hy⟩ := card_eq_one.mp (show (Q.erase g).card = 1 by rw [card_erase_of_mem hg,h2])
    have hyc := c.low (hq (show y ∈ Q.erase g by rw [hy]; exact mem_singleton_self _))
    rw [hy,value,sum_singleton]
    split
    · subst t; exact m.base.paid k hwk.symm y hyc
    exact s.seats.payment t y hyc
  have h2 : (Q.erase g).card = 2 := by rw [card_erase_of_mem hg,h3]
  split
  · subst t
    exact c.protect_first s.nn (s.toFrame.six hk).1 s.no4 m hwk hq h2
  exact s.toEquipped.protect_pair (s.loc _ hk) hq h2 ht ‹_›

omit [Fintype I] [Fintype G] [DecidableEq I] in
/-- Physical pads for the retained ticket and the first singleton. -/
theorem two_spares (hs : U.card = 6) (hQ : Q ⊆ U) (h3 : Q.card = 2 ∨ Q.card = 3)
    (hy : y ∈ U) (hyq : y ∉ Q) :
    ∃ x z, x ∈ U ∧ z ∈ U ∧ x ≠ z ∧ x ≠ y ∧ z ≠ y ∧ x ∉ Q ∧ z ∉ Q ∧
      (Q.card ≠ 2 → Q ∪ {x,y,z} = U) := by
  have hsub := insert_subset hy hQ
  have hc : (U \ insert y Q).card = 6 - (Q.card+1) := by
    rw [card_sdiff_of_subset hsub,card_insert_of_notMem hyq,hs]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U \ insert y Q).card by omega)
  obtain ⟨z,hz,hzx⟩ := exists_mem_ne (show 1 < (U \ insert y Q).card by omega) x
  obtain ⟨hxU,hxn⟩ := mem_sdiff.mp hx
  obtain ⟨hzU,hzn⟩ := mem_sdiff.mp hz
  simp only [mem_insert,not_or] at hxn hzn
  refine ⟨x,z,hxU,hzU,hzx.symm,hxn.1,hzn.1,hxn.2,hzn.2,?_⟩
  intro h
  apply eq_of_subset_of_card_le (union_subset hQ
    (insert_subset hxU (insert_subset hy (singleton_subset_iff.mpr hzU))))
  have hdis : Disjoint Q ({x,y,z} : Finset G) := by
    simp [disjoint_insert_right,hxn.2,hyq,hzn.2]
  rw [card_union_of_disjoint hdis,hs,card_insert_of_notMem (by simp [hxn.1,hzx.symm]),
    card_pair (Ne.symm hzn.1)]
  omega

set_option maxHeartbeats 800000 in
/-- The packet that releases one ticket must consume *each* pad
strictly requested with that ticket by a pure row of the other block. -/
theorem Scene.must_consume (s : Scene v C P f seed b L E)
    (u : Trio P i j k) (hr : r ∈ block L i)
    (hQ : Q ⊆ low C P f k) (hsize : Q.card = 2 ∨ Q.card = 3)
    (hpay : v r (f r) ≤ value v r Q)
    (hhead : ∀ t ∈ L k, ∀ g ∈ Q, value v t (Q.erase g) ≤ v t (f t))
    (hy : y ∈ low C P f k)
    (hw : w ∈ block L k) (hwk : w ≠ k)
    (hwant : v w (b w) < value v w {f i,y}) : y ∈ Q := by
  by_contra hyq
  obtain ⟨hul,hfi,hfj,hne,hparts⟩ := s.low_pair u
  obtain ⟨x,z,hx,hz,hxz,hxy,hzy,hxq,hzq,hfull⟩ :=
    two_spares (s.toFrame.six u.third).1 hQ hsize hy hyq
  have hxC := hul hx
  have hzC := hul hz
  have hyC := hul hy
  have hqe : f i ∉ Q := fun h => hfi (hQ h)
  have hqd : f j ∉ Q := fun h => hfj (hQ h)
  have hix : f i ≠ x := fun h => hfi (h.symm ▸ hx)
  have hiy : f i ≠ y := fun h => hfi (h.symm ▸ hy)
  have hiz : f i ≠ z := fun h => hfi (h.symm ▸ hz)
  have hjx : f j ≠ x := fun h => hfj (h.symm ▸ hx)
  have hjy : f j ≠ y := fun h => hfj (h.symm ▸ hy)
  have hjz : f j ≠ z := fun h => hfj (h.symm ▸ hz)
  have h_in_i (a : I) (ha : a ∈ block L i) : a ∈ L k :=
    s.other_in u.first u.third u.ik (mem_compl.mp ha)
  have h_in_j (a : I) (ha : a ∈ block L j) : a ∈ L k :=
    s.other_in u.second u.third u.jk (mem_compl.mp ha)
  obtain ⟨d,m⟩ := s.toEquipped.moves (s.loc _ u.third) (mem_compl.mp hw) hwk
  let p := shiftPrice v f b d L k
  let D := insert (d k) C
  have hb : ∀ t g, g ∈ D → v t g ≤ p t := s.shift_floor u.third hw hwk m
  have h0 (t : I) : 0 ≤ p t := (s.nn _ _).trans (hb t _ (mem_insert_of_mem (s.mark t)))
  have hp (t : I) (ht : t ∈ L k) : p t = v t (f t) := ite_eq_left ht
  have hsub (a : I) (ha : a ∈ block L k) : a ∉ L k := mem_compl.mp ha
  have hk := s.member u.third
  have km := s.moved u.third hw m
  have hc := (km.bare k hk hwk.symm).1
  have hd0 (t : I) (ht : t ∈ L k) (g : G) (hg : g ∉ C)
      (he : v t (f t) ≤ v t g) : g ∉ D := by
    intro hh
    have hgt := (mem_insert.mp hh).resolve_right hg
    subst g
    have hmem : d k ∈ stock L P seed k := by
      rw [← km.supply]; exact mem_image_of_mem _ (mem_erase.mpr ⟨hwk.symm,hk⟩)
    obtain ⟨a,ha,he'⟩ := mem_biUnion.mp hmem
    obtain ⟨g,hg,hlt⟩ := (s.loc _ u.third).reject s.paid (hsub _ (mem_sdiff.mp ha).1) he' hc ht
    exact hlt.not_ge ((s.top t g hg).trans he)
  have ho : Q ⊆ C := hQ.trans hul
  obtain ⟨d',hi⟩ := s.reseat u.first hr
  have pq : Service v p (Q.card = 2) D {r} Q 1 := by
    apply Service.packet s.nn (by rw [hp _ (h_in_i r hr)]; exact hpay)
    · exact fun t _ => s.shift_guard u.third hwk m hQ hsize hhead t
    exact fun h => ⟨h,ho.trans (subset_insert _ _)⟩
  have bi := hi.serve pq ho (fun t ht hn => by
    rw [hp _ (h_in_i _ ht)]; exact (hi.bare _ ht hn).2 _ (s.mark _)) h0
    (fun _ t ht hn => hd0 t (h_in_i _ ht) _ (hi.bare _ ht hn).1
      ((hi.bare _ ht hn).2 _ (s.mark _)))
  have hsx : ({f j,x} : Finset G) ⊆ C := insert_subset (s.mark j)
    (singleton_subset_iff.mpr hxC)
  have py : Service v p (Q.card = 2) D {j} {f j,x} 1 := by
    apply Service.pair s.nn _ (card_pair hjx) (hsx.trans (subset_insert _ _)) hb
    rw [hp _ (h_in_j j (s.member u.second))]
    exact single_le_sum (fun g _ => s.nn _ g) (mem_insert_self _ _)
  have bj := (s.original u.second).serve py hsx (fun t ht _ => by
    rw [hp _ (h_in_j _ ht)]; exact s.seats.payment _ _ (s.mark _)) h0
    (fun _ t ht hn => hd0 t (h_in_j _ ht) _
      (s.seats.pure t (s.barrier u.second ht hn)).1 (s.seats.payment _ _ (s.mark _)))
  have hsy : ({f i,y} : Finset G) ⊆ C := insert_subset (s.mark i)
    (singleton_subset_iff.mpr hyC)
  have pw : Service v p (Q.card = 2) D {w} {f i,y} 1 := by
    apply Service.pair s.nn _ (card_pair hiy) (hsy.trans (subset_insert _ _)) hb
    simpa [p,shiftPrice,hsub _ hw,hwk] using hwant.le
  have hdkz : d k ≠ z := fun he => hc (he.symm ▸ hzC)
  have pk : Service v p (Q.card = 2) D {k} {d k,z} 1 := by
    apply Service.pair s.nn _ (card_pair hdkz)
      (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hzC))) hb
    have hh : p k = v k (d k) := by simp [p,shiftPrice,hsub _ hk]
    rw [hh]
    exact single_le_sum (fun g _ => s.nn _ g) (mem_insert_self _ _)
  have bk := km.promote hk hwk.symm pw hsy hzC (by simp [hiz.symm,hzy]) pk
    (fun t ht hn hne => by simpa [p,shiftPrice,hsub _ ht,hne] using m.gain t hn hne) h0
  apply s.combine u bi bj bk ho hsx (insert_subset hzC hsy)
  · simp [disjoint_insert_right,hqd,hxq]
  · simp [disjoint_insert_right,hqe,hyq,hzq]
  · simp [disjoint_insert_right,hxz.symm,hjy.symm,hjz.symm,hne,hix,hxy.symm]
  · exact fun _ => ⟨rfl,subset_insert _ _,hb⟩
  intro hn
  rw [← hparts,low,← hfull hn]
  ext g
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

/-- The four-set test may be reduced to a pair with automatic head
bounds, or to a triple whose every deletion is already paid at the floor. -/
theorem Scene.test_in (s : Scene v C P f seed b L E) (hk : k ∈ P)
    (hT : T ⊆ low C P f k) (h4 : T.card = 4) (hm : f k ∈ T) :
    ∃ Q ⊆ T, (Q.card = 2 ∨ Q.card = 3) ∧
      (∃ t ∈ L k, v t (f t) ≤ value v t Q) ∧
      ∀ t ∈ L k, ∀ g ∈ Q, value v t (Q.erase g) ≤ v t (f t) := by
  by_cases he : ∃ Q ⊆ T, Q.card = 2 ∧ ∃ t ∈ L k, v t (f t) ≤ value v t Q
  · obtain ⟨Q,hq,hc,ht⟩ := he
    refine ⟨Q,hq,Or.inl hc,ht,?_⟩
    intro t _ g hg
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (Q.erase g).card = 1 by rw [card_erase_of_mem hg,hc])
    have hxC : x ∈ C := (mem_sdiff.mp (hT (hq
      (mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _))))).1
    rw [hx,value,sum_singleton]
    exact s.top t x hxC
  obtain ⟨x,hx,t,ht,hpay⟩ := s.toEquipped.four_test (s.loc _ hk) hT h4 hm
  have h3 : (T.erase x).card = 3 := by rw [card_erase_of_mem hx,h4]
  refine ⟨T.erase x,erase_subset _ _,Or.inr h3,⟨t,ht,hpay⟩,?_⟩
  intro r hr g hg
  apply le_of_not_ge
  intro h
  exact he ⟨_,(erase_subset _ _).trans (erase_subset _ _),by rw [card_erase_of_mem hg,h3],
    r,hr,h⟩

def BareDemand (v : I → G → ℝ) (b : I → G) (L : I → Finset I)
    (k : I) (Q : Finset G) : Prop :=
  ∃ w ∈ block L k, w ≠ k ∧ v w (b w) < value v w Q

/-- Two different mixed tickets cannot both be sought by pure buyers
when their two distinct pads avoid the exterior mark. No strict ranking
of labels, or compatibility of the two buyers, is assumed. -/
theorem Scene.no_both (s : Scene v C P f seed b L E) (u : Trio P i j k)
    (hx : x ∈ C \ P.image f) (hy : y ∈ C \ P.image f) (hne : x ≠ y)
    (ha : BareDemand v b L k {f i,x}) (hb : BareDemand v b L k {f j,y}) : False := by
  have hpu : C \ P.image f ⊆ low C P f k := by
    unfold low
    rw [s.toFrame.low_split u.third]
    exact subset_insert _ _
  have hpair : ({x,y} : Finset G) ⊆ low C P f k :=
    insert_subset (hpu hx) (singleton_subset_iff.mpr (hpu hy))
  have h4 : (low C P f k \ {x,y}).card = 4 := by
    rw [card_sdiff_of_subset hpair,low,(s.toFrame.six u.third).1,card_pair hne]
  have hn : f k ∉ C \ P.image f := fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ u.third)
  have hm : f k ∈ low C P f k \ {x,y} := mem_sdiff.mpr
    ⟨(s.toFrame.six u.third).2,fun h => hn ((insert_subset hx (singleton_subset_iff.mpr hy)) h)⟩
  obtain ⟨Q,hQ,hsize,⟨r,hr,hpay⟩,hhead⟩ := s.test_in u.third sdiff_subset h4 hm
  rcases s.place u hr with h|h
  · obtain ⟨w,hw,hwk,hwant⟩ := ha
    have hxx := s.must_consume u h (hQ.trans sdiff_subset) hsize hpay hhead
      (hpu hx) hw hwk hwant
    exact (mem_sdiff.mp (hQ hxx)).2 (mem_insert_self _ _)
  obtain ⟨w,hw,hwk,hwant⟩ := hb
  have hyy := s.must_consume u.swap h (hQ.trans sdiff_subset) hsize hpay hhead
    (hpu hy) hw hwk hwant
  exact (mem_sdiff.mp (hQ hyy)).2 (by simp)

end EFXNPlusFive.ThreeTop
