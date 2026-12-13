import EFXNPlusFive.ThreeInventory
import EFXNPlusFive.BasicCases
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-!
# Three distinct marked rows: capped selection

The three designated rows and every outside singleton are fixed throughout.
The omitted score is a *row*, not a movable favourite type. The cap is the
largest value of a triple avoiding the three chosen physical top labels.
-/

namespace EFXNPlusFive.ThreeTop

open Finset

variable {I G : Type*} [DecidableEq I] [dG : DecidableEq G]
  {v : I → G → ℝ} {C A B T R : Finset G} {P : Finset I}
  {f : I → G} {seed W : I → Finset G} {i t j : I} {cap : I → ℝ}

/-- A choice on precisely the original active rows, with at least one
unused atom of the eight-set. -/
structure Legal (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (seed W : I → Finset G) : Prop where
  paid : PaidThree v C P W
  fixed : ∀ k ∉ P, W k = seed k
  size : (P.biUnion W).card ≤ 7

/-- The cap is attained at some physical low triple. -/
def TripleCaps (v : I → G → ℝ) (R : Finset G) (cap : I → ℝ) : Prop :=
  ∀ k, (∃ T ⊆ R, T.card = 3 ∧ value v k T = cap k) ∧
    ∀ T ⊆ R, T.card = 3 → value v k T ≤ cap k

noncomputable def score (v : I → G → ℝ) (P : Finset I) (cap : I → ℝ)
    (i : I) (W : I → Finset G) : ℝ :=
  ∑ k ∈ P.erase i, min (value v k (W k)) (cap k)

structure Selected (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (seed : I → Finset G) (cap : I → ℝ) (i : I) (W : I → Finset G) : Prop where
  legal : Legal v C P seed W
  maximal : ∀ W', Legal v C P seed W' → score v P cap i W' ≤ score v P cap i W

omit [DecidableEq I] in
theorem seed_legal (u : PaidThree v C P seed) (hpair : ∀ k ∈ P, (seed k).card = 2) :
    Legal v C P seed seed := by
  refine ⟨u,fun _ _ => rfl,card_biUnion_le.trans ?_⟩
  rw [sum_eq_card_nsmul hpair,u.three]
  decide

omit [DecidableEq I] [DecidableEq G] in
theorem caps_exist (v : I → G → ℝ) (hR : 3 ≤ R.card) :
    ∃ cap, TripleCaps v R cap := by
  obtain ⟨T,hT,h3⟩ := exists_subset_card_eq hR
  have hne : (R.powersetCard 3).Nonempty := ⟨T,mem_powersetCard.mpr ⟨hT,h3⟩⟩
  choose best hbest hmax using fun k : I =>
    exists_max_image (R.powersetCard 3) (value v k) hne
  refine ⟨fun k => value v k (best k),fun k => ?_⟩
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hbest k)
  exact ⟨⟨best k,hs,hc,rfl⟩,fun _ ht hc => hmax _ _ (mem_powersetCard.mpr ⟨ht,hc⟩)⟩

omit [DecidableEq I] in
theorem residue_card (hc : C.card = 8) (hp : P.card = 3)
    (hf : ∀ k ∈ P, f k ∈ C) (hinj : Set.InjOn f ↑P) :
    (C \ P.image f).card = 5 := by
  have hs : P.image f ⊆ C := by
    intro g hg
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
    exact hf k hk
  rw [card_sdiff_of_subset hs,card_image_of_injOn hinj,hp,hc]

theorem select [Fintype I] [Fintype G] (h : Legal v C P seed seed) (cap : I → ℝ) (i : I) :
    ∃ W, Selected v C P seed cap i W := by
  classical
  let F := univ.filter (Legal v C P seed)
  have hne : F.Nonempty := ⟨seed,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨W,hw,hm⟩ := exists_max_image F (score v P cap i) hne
  exact ⟨W,(mem_filter.mp hw).2,fun W' hw' => hm _ (mem_filter.mpr ⟨mem_univ _,hw'⟩)⟩

/-- All three selectors use the same seats, singleton labels and cap function. -/
theorem select_three [Fintype I] [Fintype G] (u : PaidThree v C P seed)
    (hpair : ∀ k ∈ P, (seed k).card = 2) (hc : C.card = 8)
    (hf : ∀ k ∈ P, f k ∈ C) (hinj : Set.InjOn f ↑P) :
    ∃ cap, ∃ W : I → I → Finset G, TripleCaps v (C \ P.image f) cap ∧
      ∀ i ∈ P, Selected v C P seed cap i (W i) := by
  have h5 := residue_card hc u.three hf hinj
  obtain ⟨c,hc⟩ := caps_exist (R := C \ P.image f) v (by omega)
  choose W hw using select (seed_legal u hpair) c
  exact ⟨c,W,hc,fun i _ => hw i⟩

omit [DecidableEq I] in
/-- Of three distinct labels in two sets, at least two lie together. -/
theorem erase_triple (ht : T.card = 3) (hs : T ⊆ A ∪ B) :
    ∃ y ∈ T, T.erase y ⊆ A ∨ T.erase y ⊆ B := by
  have aux (D : Finset G) (hd : 2 ≤ (T ∩ D).card) :
      ∃ y ∈ T, T.erase y ⊆ D := by
    obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq hd
    have hqt := hQ.trans inter_subset_left
    have hqd := hQ.trans inter_subset_right
    obtain ⟨y,hy⟩ := card_eq_one.mp
      (show (T \ Q).card = 1 by rw [card_sdiff_of_subset hqt,ht,hq])
    have hyt := mem_sdiff.mp (show y ∈ T \ Q by rw [hy]; exact mem_singleton_self _)
    refine ⟨y,hyt.1,fun x hx => hqd ?_⟩
    obtain ⟨hne,hxt⟩ := mem_erase.mp hx
    by_contra hn
    exact hne (mem_singleton.mp (show x ∈ ({y} : Finset G) by
      rw [← hy]; exact mem_sdiff.mpr ⟨hxt,hn⟩))
  by_cases ha : 2 ≤ (T ∩ A).card
  · obtain ⟨y,hy,hd⟩ := aux A ha
    exact ⟨y,hy,Or.inl hd⟩
  have hsub : T \ A ⊆ T ∩ B := by
    intro g hg
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hg
    exact mem_inter.mpr ⟨ht,(mem_union.mp (hs ht)).resolve_left hn⟩
  have := card_sdiff_add_card_inter T A
  have := card_le_card hsub
  obtain ⟨y,hy,hd⟩ := aux B (by omega)
  exact ⟨y,hy,Or.inr hd⟩

/-- Replace the three fixed active packets by two pairs and a triple.
The proof checks every new physical head against its *actual* observer.
No lower bound on the previous active utilities is imported here. -/
theorem Legal.replace (w : Legal v C P seed W) (hv : ∀ k g, 0 ≤ v k g)
    (hP : P = {i,t,j}) (hit : i ≠ t) (hij : i ≠ j) (htj : t ≠ j)
    (ha : A.card = 2) (hb : B.card = 2) (ht : T.card = 3)
    (haC : A ⊆ C) (hbC : B ⊆ C) (htC : T ⊆ C)
    (hab : Disjoint A B) (hat : Disjoint A T) (hbt : Disjoint B T)
    (haF : ∀ g ∈ C, v i g ≤ value v i A)
    (hbF : ∀ g ∈ C, v t g ≤ value v t B)
    (htF : ∀ g ∈ C, v j g ≤ value v j T)
    (hai : ∀ g ∈ T, value v i (T.erase g) ≤ value v i A)
    (hbt' : ∀ g ∈ T, value v t (T.erase g) ≤ value v t B)
    (hpure : ∀ k ∉ P, ∀ g ∈ T, value v k (T.erase g) ≤ value v k (W k)) :
    ∃ W', Legal v C P seed W' ∧ W' i = A ∧ W' t = B ∧ W' j = T := by
  let W' := fun k => if k = i then A else if k = t then B else if k = j then T else W k
  have wi : W' i = A := by simp [W']
  have wt : W' t = B := by simp [W',hit.symm]
  have wj : W' j = T := by simp [W',hij.symm,htj.symm]
  have w0 (k : I) (hk : k ∉ P) : W' k = W k := by
    rw [hP] at hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    simp [W',hk.1,hk.2.1,hk.2.2]
  have split (k : I) (hk : k ∈ P) : k = i ∨ k = t ∨ k = j := by
    simpa only [hP,mem_insert,mem_singleton] using hk
  have act (k : I) (hk : k ∈ P) : 2 ≤ (W' k).card ∧ W' k ⊆ C := by
    rcases split k hk with rfl|rfl|rfl
    · rw [wi]
      exact ⟨ha.ge,haC⟩
    · rw [wt]
      exact ⟨hb.ge,hbC⟩
    · rw [wj]
      exact ⟨by omega,htC⟩
  have bare (k : I) (hk : k ∉ P) : ∃ g, g ∉ C ∧ W' k = {g} := by
    rw [w0 k hk]
    exact w.paid.bare k hk
  have out (k : I) (hk : k ∉ P) (g : G) (hg : g ∈ W' k) : g ∉ C := by
    obtain ⟨x,hx,he⟩ := bare _ hk
    rw [he,mem_singleton] at hg
    exact hg.symm ▸ hx
  have pay (k : I) (g : G) (hg : g ∈ C) : v k g ≤ value v k (W' k) := by
    by_cases hk : k ∈ P
    · rcases split _ hk with rfl|rfl|rfl
      · rw [wi]; exact haF g hg
      · rw [wt]; exact hbF g hg
      · rw [wj]; exact htF g hg
    rw [w0 k hk]
    exact w.paid.paid k g hg
  have pair (k : I) {Q : Finset G} (hq : Q.card = 2) (hqC : Q ⊆ C)
      (g : G) (hg : g ∈ Q) : value v k (Q.erase g) ≤ value v k (W' k) := by
    obtain ⟨x,hx⟩ := card_eq_one.mp
      (show (Q.erase g).card = 1 by rw [card_erase_of_mem hg,hq])
    have hxm : x ∈ Q := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _)
    simpa [hx,value] using pay k x (hqC hxm)
  have triple (k : I) (g : G) (hg : g ∈ T) :
      value v k (T.erase g) ≤ value v k (W' k) := by
    by_cases hk : k ∈ P
    · rcases split _ hk with rfl|rfl|rfl
      · rw [wi]; exact hai _ hg
      · rw [wt]; exact hbt' _ hg
      · rw [wj]; exact value_mono_of_nonnegative v hv _ (erase_subset _ _)
    rw [w0 k hk]
    exact hpure _ hk _ hg
  refine ⟨W',⟨⟨w.paid.three,act,bare,?_,?_,pay,?_⟩,?_,?_⟩,wi,wt,wj⟩
  · intro g hg
    obtain ⟨k,hk⟩ := w.paid.outside g hg
    have hkp : k ∉ P := fun hp => hg ((w.paid.active k hp).2 hk)
    exact ⟨k,by rwa [w0 k hkp]⟩
  · intro k l g hg hg'
    by_cases hk : k ∈ P
    · by_cases hl : l ∈ P
      · rcases split _ hk with rfl|rfl|rfl <;>
          rcases split _ hl with rfl|rfl|rfl <;>
          simp only [wi,wt,wj] at hg hg'
        · rfl
        · exact (disjoint_left.mp hab hg hg').elim
        · exact (disjoint_left.mp hat hg hg').elim
        · exact (disjoint_left.mp hab hg' hg).elim
        · rfl
        · exact (disjoint_left.mp hbt hg hg').elim
        · exact (disjoint_left.mp hat hg' hg).elim
        · exact (disjoint_left.mp hbt hg' hg).elim
        · rfl
      exact (out _ hl _ hg' ((act _ hk).2 hg)).elim
    by_cases hl : l ∈ P
    · exact (out _ hk _ hg ((act _ hl).2 hg')).elim
    rw [w0 k hk] at hg
    rw [w0 l hl] at hg'
    exact w.paid.unique k l g hg hg'
  · intro inst
    have hi : inst = dG := Subsingleton.elim _ _
    subst inst
    intro k l g hg
    by_cases hl : l ∈ P
    · rcases split _ hl with rfl|rfl|rfl
      · rw [wi] at hg ⊢; exact pair k ha haC g hg
      · rw [wt] at hg ⊢; exact pair k hb hbC g hg
      · rw [wj] at hg ⊢; exact triple k g hg
    obtain ⟨x,_,hx⟩ := bare l hl
    rw [hx,mem_singleton] at hg
    simpa [hx,hg,value] using value_nonnegative v hv k (W' k)
  · intro k hk
    exact (w0 k hk).trans (w.fixed _ hk)
  · apply card_biUnion_le.trans
    rw [hP,sum_insert (by simp [hit,hij]),sum_pair htj,wi,wt,wj,ha,hb,ht]
    decide

/-- The consequence of a blocked cut with sponsor j that is used by
the capped step. In particular the last two fields are actual inequalities,
not consequences of the selector definition. -/
structure Offers (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (f : I → G) (W : I → Finset G) (j : I) (A B : Finset G) : Prop where
  member : j ∈ P
  first : A.card = 3
  second : B.card = 3
  apart : Disjoint A B
  partition : A ∪ B = C \ (P.erase j).image f
  rejects : ∀ k ∈ P.erase j, value v k A ≤ v k (f k) ∧ value v k B ≤ v k (f k)
  heads : ∀ k ∉ P, (∀ g ∈ A, value v k (A.erase g) ≤ value v k (W k)) ∧
    (∀ g ∈ B, value v k (B.erase g) ≤ value v k (W k))
  gains : value v j (W j) < value v j A ∧ value v j (W j) < value v j B

theorem Offers.residue (o : Offers v C P f W j A B) :
    C \ P.image f ⊆ A ∪ B := by
  rw [o.partition]
  exact sdiff_subset_sdiff (Subset.refl _) (image_mono f (erase_subset _ _))

theorem Offers.one_low (o : Offers v C P f W j A B) :
    A ⊆ C \ P.image f ∨ B ⊆ C \ P.image f := by
  have low (D : Finset G) (hd : D ⊆ A ∪ B) (hx : f j ∉ D) :
      D ⊆ C \ P.image f := by
    intro x hxd
    have hh := hd hxd
    rw [o.partition] at hh
    obtain ⟨hxc,hout⟩ := mem_sdiff.mp hh
    refine mem_sdiff.mpr ⟨hxc,?_⟩
    intro hi
    obtain ⟨i,hpi,rfl⟩ := mem_image.mp hi
    by_cases h : i = j
    · exact hx (h ▸ hxd)
    exact hout (mem_image_of_mem f (mem_erase.mpr ⟨h,hpi⟩))
  by_cases hj : f j ∈ A
  · exact Or.inr (low B subset_union_right (disjoint_left.mp o.apart hj))
  exact Or.inl (low A subset_union_left hj)

theorem Offers.below_cap (o : Offers v C P f W j A B)
    (hc : TripleCaps v (C \ P.image f) cap) : value v j (W j) < cap j := by
  rcases o.one_low with ha|hb
  · exact o.gains.1.trans_le ((hc j).2 A ha o.first)
  exact o.gains.2.trans_le ((hc j).2 B hb o.second)

/-- One deletion from a cap-attaining triple leaves two labels in one
of the rejected packets. Its omitted atom is a sufficient pad. -/
theorem Offers.cap_pad (o : Offers v C P f W j A B)
    (hv : ∀ i g, 0 ≤ v i g) (hc : TripleCaps v (C \ P.image f) cap)
    (ht : t ∈ P.erase j) :
    ∃ y ∈ A ∪ B, cap t ≤ value v t {f t,y} := by
  obtain ⟨T,hts,htc,hte⟩ := (hc t).1
  obtain ⟨y,hy,hs⟩ := erase_triple htc (hts.trans o.residue)
  have hfy : f t ≠ y := fun e => (mem_sdiff.mp (hts hy)).2
    (e ▸ mem_image_of_mem f (mem_of_mem_erase ht))
  have hh : value v t (T.erase y) ≤ v t (f t) := by
    rcases hs with ha|hb
    · exact (value_mono_of_nonnegative v hv t ha).trans (o.rejects _ ht).1
    exact (value_mono_of_nonnegative v hv t hb).trans (o.rejects _ ht).2
  refine ⟨y,o.residue (hts hy),?_⟩
  rw [← hte,value,value,sum_pair hfy,← sum_erase_add T (v t) hy]
  exact add_le_add_left hh _

/-- Give the sponsored row whichever triple avoids the cap pad, then
take a second distinct free pad from the other triple. -/
theorem Offers.pick (o : Offers v C P f W j A B) {y : G} (hy : y ∈ A ∪ B) :
    ∃ T u, (T = A ∨ T = B) ∧ u ∈ A ∪ B ∧ u ≠ y ∧ y ∉ T ∧ u ∉ T := by
  rcases mem_union.mp hy with ha|hb
  · obtain ⟨u,hu,hne⟩ := exists_mem_ne (show 1 < A.card by rw [o.first]; decide) y
    exact ⟨B,u,Or.inr rfl,mem_union_left _ hu,hne,
      disjoint_left.mp o.apart ha,disjoint_left.mp o.apart hu⟩
  obtain ⟨u,hu,hne⟩ := exists_mem_ne (show 1 < B.card by rw [o.second]; decide) y
  exact ⟨A,u,Or.inl rfl,mem_union_right _ hu,hne,
    disjoint_left.mp o.apart.symm hb,disjoint_left.mp o.apart.symm hu⟩

theorem Offers.misses (o : Offers v C P f W j A B) {k : I} (hk : k ∈ P.erase j) :
    f k ∉ A ∪ B := by
  rw [o.partition]
  exact fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ hk)

/-- A blocked selector cannot leave the unscored row inside the
unreached pair. Equivalently its sole exterior sponsor must be that row. -/
theorem Selected.sponsor_eq (sel : Selected v C P seed cap i W)
    (hv : ∀ k g, 0 ≤ v k g) (hf : ∀ k ∈ P, f k ∈ C)
    (htop : ∀ k ∈ P, ∀ g ∈ C, v k g ≤ v k (f k))
    (hinj : Set.InjOn f ↑P) (hc : TripleCaps v (C \ P.image f) cap)
    (hi : i ∈ P) (o : Offers v C P f W j A B) :
    j = i := by
  by_contra hji
  have htwo : (P.erase i).card = 2 := by
    rw [card_erase_of_mem hi,sel.legal.paid.three]
  have hj := o.member
  have hje := mem_erase.mpr ⟨hji,hj⟩
  obtain ⟨t,ht⟩ := card_eq_one.mp
    (show ((P.erase i).erase j).card = 1 by rw [card_erase_of_mem hje,htwo])
  have htmem : t ∈ (P.erase i).erase j := by rw [ht]; exact mem_singleton_self _
  obtain ⟨htj,hti'⟩ := mem_erase.mp htmem
  obtain ⟨hti,htP⟩ := mem_erase.mp hti'
  have hpi : i ∈ P.erase j := mem_erase.mpr ⟨(Ne.symm hji),hi⟩
  have hpt : t ∈ P.erase j := mem_erase.mpr ⟨htj,htP⟩
  have hith : f i ≠ f t := fun e => hti (hinj hi htP e).symm
  have herase : P.erase i = {t,j} := by
    rw [← insert_erase hje,ht,pair_comm]
  have hrows : P = {i,t,j} := by
    calc
      P = insert i (P.erase i) := (insert_erase hi).symm
      _ = {i,t,j} := by rw [herase]
  obtain ⟨y,hy,hcap⟩ := o.cap_pad hv hc hpt
  obtain ⟨T,u,hT,hu,huy,hyT,huT⟩ := o.pick hy
  have hAB : A ∪ B ⊆ C := by rw [o.partition]; exact sdiff_subset
  have hts : T ⊆ A ∪ B := by
    rcases hT with rfl|rfl
    · exact subset_union_left
    exact subset_union_right
  have htc : T.card = 3 := by
    rcases hT with rfl|rfl
    · exact o.first
    exact o.second
  have hgain : value v j (W j) < value v j T := by
    rcases hT with rfl|rfl
    · exact o.gains.1
    exact o.gains.2
  have hbuy (k : I) (hk : k ∈ P.erase j) : value v k T ≤ v k (f k) := by
    rcases hT with rfl|rfl
    · exact (o.rejects _ hk).1
    exact (o.rejects _ hk).2
  have hpure (k : I) (hk : k ∉ P) :
      ∀ g ∈ T, value v k (T.erase g) ≤ value v k (W k) := by
    rcases hT with rfl|rfl
    · exact (o.heads _ hk).1
    exact (o.heads _ hk).2
  have hia := o.misses hpi
  have hta := o.misses hpt
  have hiu : f i ≠ u := fun e => hia (e.symm ▸ hu)
  have hty : f t ≠ y := fun e => hta (e.symm ▸ hy)
  have hpair : Disjoint ({f i,u} : Finset G) {f t,y} := by
    apply disjoint_left.mpr
    intro g h1 h2
    simp only [mem_insert,mem_singleton] at h1 h2
    rcases h1 with rfl|rfl
    · exact hia ((h2.resolve_left hith).symm ▸ hy)
    · exact hta ((h2.resolve_right huy) ▸ hu)
  have hdis (k : I) (hk : k ∈ P.erase j) {x : G} (hx : x ∉ T) :
      Disjoint ({f k,x} : Finset G) T := by
    apply disjoint_left.mpr
    intro g hg hh
    rcases mem_insert.mp hg with rfl|hg
    · exact o.misses hk (hts hh)
    exact hx ((mem_singleton.mp hg) ▸ hh)
  have hplus (k : I) (x : G) : v k (f k) ≤ value v k {f k,x} := by
    simpa [value] using value_mono_of_nonnegative v hv k
      (singleton_subset_iff.mpr (show f k ∈ ({f k,x} : Finset G) from mem_insert_self _ _))
  obtain ⟨W',hw',_,hwt,hwj⟩ := sel.legal.replace hv hrows hti.symm (Ne.symm hji) htj
    (card_pair hiu) (card_pair hty) htc
    (insert_subset (hf i hi) (singleton_subset_iff.mpr (hAB hu)))
    (insert_subset (hf t htP) (singleton_subset_iff.mpr (hAB hy)))
    (hts.trans hAB) hpair (hdis _ hpi huT) (hdis _ hpt hyT)
    (fun g hg => (htop _ hi _ hg).trans (hplus _ _))
    (fun g hg => (htop _ htP _ hg).trans (hplus _ _))
    (fun g hg => (sel.legal.paid.paid j g hg).trans hgain.le)
    (fun g _ => (value_mono_of_nonnegative v hv _ (erase_subset g T)).trans
      ((hbuy _ hpi).trans (hplus _ _)))
    (fun g _ => (value_mono_of_nonnegative v hv _ (erase_subset g T)).trans
      ((hbuy _ hpt).trans (hplus _ _))) hpure
  have hm := sel.maximal W' hw'
  rw [score,score,herase,sum_pair htj,sum_pair htj,hwt,hwj,min_eq_right hcap] at hm
  have hlt := lt_min hgain (o.below_cap hc)
  exact (not_lt_of_ge hm) (add_lt_add_of_le_of_lt (min_le_right _ _)
    ((min_le_left _ _).trans_lt hlt))

end EFXNPlusFive.ThreeTop
