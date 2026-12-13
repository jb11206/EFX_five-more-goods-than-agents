import EFXNPlusFive.ThreeTopService

/-! # The physical singleton stock and the three-way composition rule -/

namespace EFXNPlusFive.ThreeTop
open Finset Matching PaidFour TwoFlexibleReduction

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {p : I → ℝ} {C Q T U S D : Finset G} {P K : Finset I}
  {f b d : I → G} {seed : I → Finset G} {i j k r t : I}
  {L : I → Finset I} {E : I → Finset G} {reg : Prop} {a a' a'' : ℕ}

abbrev block (L : I → Finset I) (i : I) := (L i)ᶜ
abbrev stock (L : I → Finset I) (P : Finset I) (seed : I → Finset G) (i : I) :=
  (block L i \ P).biUnion seed

/-- All labels in this block's pure stock are assigned to different
rows other than t, with each paying the original floor. -/
structure Crew (v : I → G → ℝ) (C : Finset G) (K : Finset I) (S : Finset G)
    (t : I) (d : I → G) : Prop where
  member : t ∈ K
  distinct : Set.InjOn d ↑(K.erase t)
  supply : (K.erase t).image d = S
  bare : ∀ r ∈ K, r ≠ t → d r ∉ C ∧ ∀ g ∈ C, v r g ≤ v r (d r)

theorem Scene.member (s : Scene v C P f seed b L E) (hi : i ∈ P) : i ∈ block L i :=
  mem_compl.mpr (s.loc _ hi).out

theorem Scene.barrier (s : Scene v C P f seed b L E) (hi : i ∈ P)
    (hr : r ∈ block L i) (hn : r ≠ i) : r ∉ P :=
  fun hp => hn ((s.loc i hi).out_only hp (mem_compl.mp hr))

theorem Scene.stock_out (s : Scene v C P f seed b L E) (i : I) :
    Disjoint (stock L P seed i) C := by
  apply disjoint_left.mpr
  intro g hg
  obtain ⟨r,hr,he⟩ := mem_biUnion.mp hg
  obtain ⟨x,hx,hb⟩ := s.paid.bare _ (mem_sdiff.mp hr).2
  rw [hb,mem_singleton] at he
  rwa [he]

theorem Scene.disjoint_rows (s : Scene v C P f seed b L E) (hi : i ∈ P) (hj : j ∈ P)
    (hne : i ≠ j) : Disjoint (block L i) (block L j) :=
  disjoint_left.mpr fun {_} ha hb => mem_compl.mp hb (s.other_in hi hj hne (mem_compl.mp ha))

theorem Scene.disjoint_stock (s : Scene v C P f seed b L E) (hi : i ∈ P) (hj : j ∈ P)
    (hne : i ≠ j) : Disjoint (stock L P seed i) (stock L P seed j) := by
  apply disjoint_left.mpr
  intro g hg hh
  obtain ⟨r,hr,he⟩ := mem_biUnion.mp hg
  obtain ⟨t,ht,hh⟩ := mem_biUnion.mp hh
  have eq := s.paid.unique r t g he hh
  subst t
  exact disjoint_left.mp (s.disjoint_rows hi hj hne) (mem_sdiff.mp hr).1 (mem_sdiff.mp ht).1

theorem Scene.crew (s : Scene v C P f seed b L E) (hi : i ∈ P)
    (hr : r ∈ block L i) (hd : Set.InjOn d ↑((block L i).erase r))
    (hp : ∀ t ∈ block L i, t ≠ r → d t ∉ C ∧ ∀ g ∈ C, v t g ≤ v t (d t)) :
    Crew v C (block L i) (stock L P seed i) r d := by
  refine ⟨hr,hd,?_,hp⟩
  apply eq_of_subset_of_card_le
  · rw [stock,s.toFrame.block_stock s.loc hi]
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨hne,hm⟩ := mem_erase.mp ht
    exact mem_biUnion.mpr ⟨t,hm,mem_eligible.mpr (hp t hm hne)⟩
  rw [card_image_of_injOn hd]
  exact (s.release hi (mem_compl.mp hr)).card_eq.ge

theorem Scene.original (s : Scene v C P f seed b L E) (hi : i ∈ P) :
    Crew v C (block L i) (stock L P seed i) i b :=
  s.crew hi (s.member hi) s.seats.distinct.injOn fun _ hr hn =>
    ⟨(s.seats.pure _ (s.barrier hi hr hn)).1,s.seats.payment _⟩

theorem Scene.reseat (s : Scene v C P f seed b L E) (hi : i ∈ P) (hr : r ∈ block L i) :
    ∃ d, Crew v C (block L i) (stock L P seed i) r d := by
  classical
  obtain ⟨m,hm,he,_⟩ := s.release hi (mem_compl.mp hr)
  let d (t : I) := if h : t ∈ (block L i).erase r then m ⟨t,h⟩ else b t
  have hd (t : I) (ht : t ∈ (block L i).erase r) : d t = m ⟨t,ht⟩ := dite_eq_left ht
  refine ⟨d,s.crew (d := d) hi hr ?_ ?_⟩
  · intro t ht u hu eq
    rw [hd t ht,hd u hu] at eq
    exact congrArg Subtype.val (hm eq)
  intro t ht hn
  rw [hd t (mem_erase.mpr ⟨hn,ht⟩)]
  exact mem_eligible.mp (he ⟨t,mem_erase.mpr ⟨hn,ht⟩⟩)

theorem Scene.moved (s : Scene v C P f seed b L E) (hi : i ∈ P)
    (hr : r ∈ block L i)
    (m : Move v C (C \ (P.erase i).image f) seed (P.erase i) i r b d) :
    Crew v C (block L i) (stock L P seed i) r d := by
  apply s.crew hi hr
  · intro x hx y hy he
    exact m.base.inj _ _ (mem_erase.mp hx).1 (mem_erase.mp hy).1 he
  intro t ht hn
  refine ⟨fun hh => ?_,m.base.paid _ hn⟩
  have hp := (m.base.active _ hn).mp hh
  exact mem_compl.mp ht ((s.toFrame.cut s.seats (s.loc _ hi)).inner hp)

omit [Fintype I] [Fintype G] in
/-- Install the single active packet in a ticket block and leave the
other rows at the specified singleton matching. -/
theorem Crew.serve (c : Crew v C K S t d)
    (h : Service v p reg D {t} Q a) (hq : Q ⊆ C)
    (hpay : ∀ r ∈ K, r ≠ t → p r ≤ v r (d r)) (h0 : ∀ r, 0 ≤ p r)
    (hbare : reg → ∀ r ∈ K, r ≠ t → d r ∉ D) :
    Service v p reg D K (S ∪ Q) a := by
  have hbs := Service.bare (reg := reg) (D := D) c.distinct
    (fun r hr => hpay r (mem_erase.mp hr).2 (mem_erase.mp hr).1) h0
    (fun h' r hr => hbare h' r (mem_erase.mp hr).2 (mem_erase.mp hr).1)
  have hdis : Disjoint ((K.erase t).image d) Q := by
    apply disjoint_left.mpr
    intro g hg hm
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hg
    exact (c.bare _ (mem_erase.mp hr).2 (mem_erase.mp hr).1).1 (hq hm)
  have hj := hbs.merge h hdis (disjoint_singleton_right.mpr (notMem_erase _ _))
  rwa [c.supply,union_singleton,insert_erase c.member,Nat.zero_add] at hj

omit [Fintype I] [Fintype G] in
/-- In a shifted block the first bare label is itself promoted to
a paid pair. It is removed from the old stock before merging it back. -/
theorem Crew.promote (c : Crew v C K S t d) (hk : k ∈ K) (hne : k ≠ t)
    (h : Service v p reg (insert (d k) C) {t} Q 1) (hq : Q ⊆ C)
    {x : G} (hx : x ∈ C) (hn : x ∉ Q)
    (had : Service v p reg (insert (d k) C) {k} {d k,x} 1)
    (hpay : ∀ r ∈ K, r ≠ t → r ≠ k → p r ≤ v r (d r)) (h0 : ∀ r, 0 ≤ p r) :
    Service v p reg (insert (d k) C) K (S ∪ insert x Q) 2 := by
  have hkt := mem_erase.mpr ⟨hne,hk⟩
  have hkc := (c.bare _ hk hne).1
  have hd : ((K.erase t).erase k).image d = S.erase (d k) := by
    rw [← c.supply]
    ext g
    constructor
    · intro hg
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hg
      obtain ⟨hne',hm⟩ := mem_erase.mp hr
      exact mem_erase.mpr ⟨fun he => hne' (c.distinct hm hkt he),mem_image_of_mem _ hm⟩
    intro hg
    obtain ⟨hne',hm⟩ := mem_erase.mp hg
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hm
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun he => hne' (congrArg d he),hr⟩)
  have hv : Crew v C (K.erase k) (S.erase (d k)) t d := by
    refine ⟨mem_erase.mpr ⟨hne.symm,c.member⟩,?_,?_,?_⟩
    · rw [erase_right_comm]
      exact fun _ ha _ hb => c.distinct (mem_of_mem_erase ha) (mem_of_mem_erase hb)
    · rw [erase_right_comm]
      exact hd
    exact fun r hr => c.bare r (mem_of_mem_erase hr)
  have hs : Service v p reg (insert (d k) C) (K.erase k) (S.erase (d k) ∪ Q) 1 :=
    hv.serve h hq (fun r hr ht => hpay r (mem_of_mem_erase hr) ht (mem_erase.mp hr).1) h0
      (fun _ r hr ht hg => (mem_insert.mp hg).elim
        (fun he => (mem_erase.mp hr).1 (c.distinct (mem_erase.mpr
          ⟨ht,mem_of_mem_erase hr⟩) hkt he)) ((c.bare r (mem_of_mem_erase hr) ht).1))
  have hdis : Disjoint (S.erase (d k) ∪ Q) ({d k,x} : Finset G) := by
    apply disjoint_left.mpr
    intro g hg hm
    rcases mem_union.mp hg with hg|hg
    · rcases mem_insert.mp hm with he|he
      · exact (mem_erase.mp hg).1 he
      have hgs := mem_of_mem_erase hg
      rw [← c.supply] at hgs
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hgs
      exact (c.bare _ (mem_erase.mp hr).2 (mem_erase.mp hr).1).1 ((mem_singleton.mp he).symm ▸ hx)
    rcases mem_insert.mp hm with rfl|he
    · exact hkc (hq hg)
    exact hn (mem_singleton.mp he ▸ hg)
  have hg := hs.merge had hdis (disjoint_singleton_right.mpr (notMem_erase _ _))
  have hks : d k ∈ S := by rw [← c.supply]; exact mem_image_of_mem _ hkt
  have he : S.erase (d k) ∪ Q ∪ {d k,x} = S ∪ insert x Q := by
    ext g
    by_cases ha : g = d k
    · subst g; simp [hks]
    simp only [mem_union,mem_erase,mem_insert,mem_singleton]
    tauto
  rwa [union_singleton,insert_erase hk,he] at hg

structure Trio (P : Finset I) (i j k : I) : Prop where
  first : i ∈ P
  second : j ∈ P
  third : k ∈ P
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  all : ∀ r ∈ P, r = i ∨ r = j ∨ r = k

omit [Fintype I] [DecidableEq I] in
theorem Trio.swap (u : Trio P i j k) : Trio P j i k :=
  ⟨u.second,u.first,u.third,u.ij.symm,u.jk,u.ik,fun r h => by
    rcases u.all r h with h|h|h <;> simp [h]⟩

omit [Fintype I] [DecidableEq I] in
theorem Trio.cycle (u : Trio P i j k) : Trio P j k i :=
  ⟨u.second,u.third,u.first,u.jk,u.ij.symm,u.ik.symm,fun r h => by
    rcases u.all r h with h|h|h <;> simp [h]⟩

theorem Scene.trio_of (s : Scene v C P f seed b L E) (hi : i ∈ P)
    (hj : j ∈ P) (hne : i ≠ j) : ∃ k, Trio P i j k := by
  have h1 : ((P.erase i).erase j).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hj⟩),card_erase_of_mem hi,s.paid.three]
  obtain ⟨k,hk⟩ := card_eq_one.mp h1
  have hm : k ∈ (P.erase i).erase j := by rw [hk]; exact mem_singleton_self _
  obtain ⟨hkj,hki⟩ := mem_erase.mp hm
  refine ⟨k,hi,hj,(mem_erase.mp hki).2,hne,(mem_erase.mp hki).1.symm,hkj.symm,?_⟩
  intro r hr
  by_cases hri : r = i
  · exact Or.inl hri
  by_cases hrj : r = j
  · exact Or.inr (Or.inl hrj)
  exact Or.inr (Or.inr (mem_singleton.mp (by rw [← hk]; exact mem_erase.mpr ⟨hrj,mem_erase.mpr ⟨hri,hr⟩⟩)))

theorem Scene.all_rows (s : Scene v C P f seed b L E) (u : Trio P i j k) :
    block L i ∪ block L j ∪ block L k = univ := by
  apply eq_univ_of_forall
  intro r
  obtain ⟨a,ha,he⟩ := s.toFrame.top_labels s.loc r
  have hm : r ∈ block L a := mem_compl.mpr ((s.exterior ha r).mpr he)
  rcases u.all _ ha with rfl|rfl|rfl <;> simp [hm]

theorem Scene.all_stock (s : Scene v C P f seed b L E) (u : Trio P i j k) :
    stock L P seed i ∪ stock L P seed j ∪ stock L P seed k = univ \ C := by
  ext g
  constructor
  · intro hg
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hg with hg|hg
    · rcases mem_union.mp hg with hg|hg
      · exact disjoint_left.mp (s.stock_out _) hg
      exact disjoint_left.mp (s.stock_out _) hg
    exact disjoint_left.mp (s.stock_out _) hg
  intro hg
  have hn := (mem_sdiff.mp hg).2
  obtain ⟨r,hr⟩ := s.paid.outside _ hn
  have hp : r ∉ P := fun h => hn ((s.paid.active _ h).2 hr)
  have hm : r ∈ block L i ∪ block L j ∪ block L k := by rw [s.all_rows u]; exact mem_univ _
  have hit (a : I) (ha : r ∈ block L a) : g ∈ stock L P seed a :=
    mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨ha,hp⟩,hr⟩
  rcases mem_union.mp hm with hm|hm
  · rcases mem_union.mp hm with hm|hm
    · exact mem_union_left _ (mem_union_left _ (hit _ hm))
    exact mem_union_left _ (mem_union_right _ (hit _ hm))
  exact mem_union_right _ (hit _ hm)

theorem Scene.combine (s : Scene v C P f seed b L E) (u : Trio P i j k)
    (hw : Service v p reg D (block L i) (stock L P seed i ∪ Q) a)
    (hy : Service v p reg D (block L j) (stock L P seed j ∪ T) a')
    (hz : Service v p reg D (block L k) (stock L P seed k ∪ U) a'')
    (hq : Q ⊆ C) (ht : T ⊆ C) (hu : U ⊆ C)
    (hqt : Disjoint Q T) (hqu : Disjoint Q U) (htu : Disjoint T U)
    (hfour : reg → a+a'+a'' = 4 ∧ C ⊆ D ∧ ∀ r g, g ∈ D → v r g ≤ p r)
    (hfull : ¬reg → Q ∪ T ∪ U = C) : False := by
  have aux {x y : I} {R S : Finset G} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y)
      (hr : R ⊆ C) (hs : S ⊆ C) (h : Disjoint R S) :
      Disjoint (stock L P seed x ∪ R) (stock L P seed y ∪ S) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨s.disjoint_stock hx hy hne,(s.stock_out x).mono_right hs⟩,disjoint_union_right.mpr
      ⟨(s.stock_out y).symm.mono_left hr,h⟩⟩
  have xy := hw.merge hy (aux u.first u.second u.ij hq ht hqt)
    (s.disjoint_rows u.first u.second u.ij)
  have all := xy.merge hz (disjoint_union_left.mpr
    ⟨aux u.first u.third u.ik hq hu hqu,aux u.second u.third u.jk ht hu htu⟩)
    (disjoint_union_left.mpr
      ⟨s.disjoint_rows u.first u.third u.ik,s.disjoint_rows u.second u.third u.jk⟩)
  have hlabels : stock L P seed i ∪ Q ∪ (stock L P seed j ∪ T) ∪ (stock L P seed k ∪ U) =
      univ \ C ∪ (Q ∪ T ∪ U) := by
    rw [← s.all_stock u]
    ext g; simp only [mem_union]; tauto
  rw [s.all_rows u,hlabels] at all
  have hreg (hr : reg) : a+a'+a'' = 4 ∧ ∀ g ∉ D, g ∈ univ \ C ∪ (Q ∪ T ∪ U) :=
    ⟨(hfour hr).1,fun g hg => mem_union_left _ (mem_sdiff.mpr
      ⟨mem_univ _,fun hh => hg ((hfour hr).2.1 hh)⟩)⟩
  have hfin (hn : ¬reg) : univ \ C ∪ (Q ∪ T ∪ U) = univ := by
    rw [hfull hn]
    ext g
    simp only [mem_union,mem_sdiff,mem_univ]
    tauto
  exact (all.finish hreg hfin (fun h => (hfour h).2.2)).elim s.no s.no4

end EFXNPlusFive.ThreeTop
