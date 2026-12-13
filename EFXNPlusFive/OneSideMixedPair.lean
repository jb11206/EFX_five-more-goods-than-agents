import EFXNPlusFive.OneSideMixedSeats

/-!
# The first low-pair test at the two independently exposed inner zones

A single low pair on the second zone forces the two k-containing
heads on the remaining U goods to be guarded everywhere off that zone.
-/
namespace EFXNPlusFive.OneSide.Scene
open Finset Matching PaidFour TwoTops Early

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    (s : Scene I G) {i q m : I} {r u a : G} {P : Finset G}

theorem hmem : s.h ∈ s.C := by
  rw [← s.zones.last s.t s.out]; exact s.top.mem _

theorem kmem : s.k ∈ s.C := by
  obtain ⟨p,_,hp⟩ := s.kRow
  rw [← hp]; exact s.top.mem _

theorem six : s.L.card = 6 := by
  rw [L,← s.data.partition,card_union_of_disjoint s.data.apart,s.data.left.1,s.data.right.1]

theorem YL : s.Y ⊆ s.L := by rw [L,← s.data.partition]; exact subset_union_left
theorem UL : s.U ⊆ s.L := by rw [L,← s.data.partition]; exact subset_union_right
theorem LC : s.L ⊆ s.C := sdiff_subset

theorem hlow : s.h ∉ s.L := by
  rw [L,s.zones.all]; simp
theorem klow : s.k ∉ s.L := by
  rw [L,s.zones.all]; simp

theorem hne (hr : r ∈ s.L) : s.h ≠ r := fun e => s.hlow (e.symm ▸ hr)
theorem kne (hr : r ∈ s.L) : s.k ≠ r := fun e => s.klow (e.symm ▸ hr)

theorem hpair (hq : q ∈ s.X) (hr : r ∈ s.L) : FundedPair s.v s.C q {s.h,r} := by
  rw [← s.zones.first q hq]
  exact s.top.funds s.nn (s.LC hr) (by rw [s.zones.first q hq]; exact s.hne hr)

theorem kpair (hp : s.f i = s.k) (hr : r ∈ s.L) : FundedPair s.v s.C i {s.k,r} := by
  rw [← hp]
  exact s.top.funds s.nn (s.LC hr) (by rw [hp]; exact s.kne hr)

theorem richer (hr : r ∈ s.W s.t) :
    value s.v s.t (s.W s.t) < value s.v s.t {s.h,r} := by
  have hrl := s.YL (s.sub hr)
  have hq : (s.W s.t |>.erase r).card = 1 := by rw [card_erase_of_mem hr,s.pair]
  obtain ⟨a,ha⟩ := card_eq_one.mp hq
  have hae : a ∈ (s.W s.t).erase r := by rw [ha]; exact mem_singleton_self _
  obtain ⟨har,hma⟩ := mem_erase.mp hae
  have he : s.W s.t = {r,a} := by rw [← ha,insert_erase hr]
  have hp := s.top.price s.t a (s.LC (s.YL (s.sub hma)))
  rw [s.zones.last _ s.out] at hp
  apply lt_of_le_of_ne
  · rw [he]
    simp only [value,sum_insert (show r ∉ ({a} : Finset G) by simp [har.symm]),
      sum_insert (show s.h ∉ ({r} : Finset G) by simp [s.hne hrl]),sum_singleton]
    linarith
  · intro eq
    apply s.hlow
    apply s.YL
    apply s.sub
    rw [s.generic _ eq]
    exact mem_insert_self _ _

theorem spare (hP : P.card = 2) (_hr : r ∈ s.L) :
    ∃ a ∈ s.L, a ∉ P ∧ a ≠ r := by
  have hc : (insert r P).card < s.L.card := by
    rw [s.six]
    have := card_insert_le r P
    omega
  obtain ⟨a,ha,hb⟩ := exists_mem_notMem_of_card_lt_card hc
  exact ⟨a,ha,fun h => hb (mem_insert_of_mem h),fun e => hb (mem_insert.mpr (Or.inl e))⟩

theorem low_end (hi : i ∈ s.Z) (hp : FundedPair s.v s.C i P) :
    ∃ r ∈ s.W s.t, r ∉ P := by
  by_contra! hn
  have he := eq_of_subset_of_card_le (show s.W s.t ⊆ P from hn) (hp.two.trans s.pair.symm).le
  have hs := s.sub
  rw [he] at hs
  exact (s.data.low i hi).1.not_ge
    ((hp.pays _ (s.top.mem _)).trans (value_mono_of_nonnegative s.v s.nn _ hs))

theorem no_X_pair (hq : q ∈ s.X) (hl : P ⊆ s.L) (hp : FundedPair s.v s.C q P) : False := by
  obtain ⟨m,hm,hk⟩ := s.kRow
  obtain ⟨r,hr,hrp⟩ := s.low_end (s.XZ hq) hp
  have hrl := s.YL (s.sub hr)
  obtain ⟨a,ha,hap,har⟩ := s.spare hp.two hrl
  apply s.no_three hq hm s.out hp (s.kpair hk ha)
    (insert_subset s.hmem (singleton_subset_iff.mpr (s.LC hrl))) (card_pair (s.hne hrl))
    (s.richer hr)
  · exact disjoint_insert_right.mpr ⟨fun h => s.klow (hl h),disjoint_singleton_right.mpr hap⟩
  · exact disjoint_insert_right.mpr ⟨fun h => s.hlow (hl h),disjoint_singleton_right.mpr hrp⟩
  · simp [s.zones.diff,(s.kne hrl).symm,s.hne ha,har.symm]

theorem buy_X_pair (hq : q ∈ s.X) (hl : P ⊆ s.L) (hp : P.card = 2) :
    value s.v q P ≤ s.retain q := by
  by_contra! h
  exact s.no_X_pair hq hl ⟨hp,hl.trans s.LC,fun _ hg => (s.pays _ _ hg).trans h.le⟩

theorem off_M (hm : m ∈ s.M) (hl : P ⊆ s.L) (hp : FundedPair s.v s.C m P)
    (hu : u ∈ s.U) (hup : u ∉ P) (hi : i ∉ s.M) :
    value s.v i {s.k,u} ≤ s.retain i := by
  have hul := s.UL hu
  have h2 := card_pair (s.kne hul)
  have hsub : ({s.k,u} : Finset G) ⊆ s.C :=
    insert_subset s.kmem (singleton_subset_iff.mpr (s.LC hul))
  have hkP : Disjoint ({s.k,u} : Finset G) P :=
    disjoint_insert_left.mpr ⟨fun h => s.klow (hl h),disjoint_singleton_left.mpr hup⟩
  by_contra! h
  by_cases hz : i ∈ s.Z
  · have hq : i ∈ s.X := by
      rw [← s.zones.partition] at hz
      exact (mem_union.mp hz).resolve_right hi
    obtain ⟨r,hr,hrp⟩ := s.low_end (s.MZ hm) hp
    have hrl := s.YL (s.sub hr)
    have hur : u ≠ r := fun e => disjoint_left.mp s.data.apart (s.sub hr) (e ▸ hu)
    have hQ : FundedPair s.v s.C i {s.k,u} :=
      ⟨h2,hsub,fun _ hg => (s.pays _ _ hg).trans h.le⟩
    apply s.no_three hq hm s.out hQ hp
      (insert_subset s.hmem (singleton_subset_iff.mpr (s.LC hrl))) (card_pair (s.hne hrl))
      (s.richer hr) hkP
    · simp [s.zones.diff,(s.kne hrl).symm,s.hne hul,hur.symm]
    · exact disjoint_insert_right.mpr ⟨fun h => s.hlow (hl h),disjoint_singleton_right.mpr hrp⟩
  · obtain ⟨q,hq⟩ := s.zones.nonempty
    obtain ⟨r,hr,hrp,hru⟩ := s.spare hp.two hul
    rw [s.outside hz] at h
    apply s.no_three hq hm hz (s.hpair hq hr) hp hsub h2 h _ _ hkP.symm
    · exact disjoint_insert_left.mpr ⟨fun h => s.hlow (hl h),disjoint_singleton_left.mpr hrp⟩
    · simp [s.zones.diff.symm,(s.hne hul).symm,s.kne hr,hru.symm]

theorem split_pair (hm : m ∈ s.M) (hl : P ⊆ s.L) (hp : FundedPair s.v s.C m P) :
    ∃ u ∈ s.U, u ∈ P ∧ Disjoint (s.U.erase u) P := by
  have hU : ¬P ⊆ s.U := fun hh => (s.data.low _ (s.MZ hm)).2.not_ge
    ((hp.pays _ (s.top.mem _)).trans (value_mono_of_nonnegative _ s.nn _ hh))
  have hY : ¬P ⊆ s.Y := fun hh => (s.data.low _ (s.MZ hm)).1.not_ge
    ((hp.pays _ (s.top.mem _)).trans (value_mono_of_nonnegative _ s.nn _ hh))
  obtain ⟨u,hup,huy⟩ := not_subset.mp hY
  have hu : u ∈ s.U := by
    have h := hl hup
    rw [L,← s.data.partition] at h
    exact (mem_union.mp h).resolve_left huy
  refine ⟨u,hu,hup,disjoint_left.mpr ?_⟩
  intro a ha hap
  obtain ⟨hau,hau'⟩ := mem_erase.mp ha
  have he := eq_of_subset_of_card_le
    (insert_subset hap (singleton_subset_iff.mpr hup)) (hp.two.trans (card_pair hau).symm).le
  exact hU (he ▸ insert_subset hau' (singleton_subset_iff.mpr hu))

theorem low_head (hl : P ⊆ s.Y ∨ P ⊆ s.U) (h2 : P.card = 2) (i : I) :
    value s.v i P ≤ s.retain i := by
  by_cases hi : i ∈ s.Z
  · rw [s.inside hi]
    rcases hl with hy | hu
    · exact (value_mono_of_nonnegative _ s.nn _ hy).trans (s.data.low _ hi).1.le
    · exact (value_mono_of_nonnegative _ s.nn _ hu).trans (s.data.low _ hi).2.le
  rw [s.outside hi]
  exact s.data.low_pair s.prior.paid s.top s.nn hl h2 i

theorem Yguard (i : I) :
    Covers s.v i (s.W i) s.Y ∧ ∀ g ∈ s.Y, value s.v i (s.Y.erase g) ≤ s.retain i := by
  have hg (g) (hg : g ∈ s.Y) := s.low_head (Or.inl (erase_subset g s.Y))
    (by rw [card_erase_of_mem hg,s.data.left.1]) i
  refine ⟨fun g h => (hg g h).trans ?_,hg⟩
  by_cases hi : i ∈ s.Z
  · rw [s.inside hi]; exact s.prior.paid.paid _ _ (s.top.mem _)
  rw [s.outside hi]

#print axioms no_X_pair
#print axioms off_M
end EFXNPlusFive.OneSide.Scene
