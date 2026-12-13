import EFXNPlusFive.OneSideExterior

/-!
# Contracting a mobile triple on the one-sided route

The local Hall calculation uses the original noncentral vacancy.
It needs two top labels on a deficient two-hole side, not a global
matching with tops added. The hole may move after contraction. A real
supported pair and a distinct packet disjoint from the original low
edge supply the surviving bridge of OneSideExterior.
-/
namespace EFXNPlusFive.OneSide.MobileSide
open Finset Matching PaidFour TwoTops FreeHole

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C X : Finset G} {k h : G} {s u t b : I}
    {P Z R H D Y : Finset I} {A B : I → Finset G} {f : I → G}

theorem shrink_hall (a : Mobile v C k s P A) (rank : SideRank v C D f h)
    (other : f s ≠ h)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8) (h7 : (P.biUnion A).card = 7)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k)
    (hu : u ∈ P) (h3 : (A u).card = 3) (hp : ∀ i ∈ P, i ≠ u → (A i).card = 2)
    (z : Shut v C k s A Z) (hY : Y ⊆ Z) :
    Y.card ≤ (Y.biUnion (shrinkSlots v C k A Z s u)).card + 1 := by
  classical
  by_contra bad
  have home (i : I) (hi : i ∈ Y) (his : i ≠ s) (hiu : i ≠ u) :
      i ∈ shrinkSlots v C k A Z s u i := by
    refine mem_shrinkSlots.mpr ⟨mem_erase.mpr ⟨his, hY hi⟩, ?_⟩
    rw [ite_eq_right hiu]
    exact (a.paid i his).1
  obtain ⟨hs, huY, heq⟩ := deficit_two home bad
  have reject (i : I) (hi : i ∈ Y) (Q : Finset G) (hQ : Q ⊆ A u) (hc : Q.card = 2) :
      ¬ AtFloor v C k i Q := by
    intro h
    have hm : u ∈ shrinkSlots v C k A Z s u i := by
      refine mem_shrinkSlots.mpr ⟨mem_erase.mpr
        ⟨(mem_erase.mp huY).1, hY (mem_of_mem_erase huY)⟩, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨Q, hQ, hc, h⟩
    have hm' := mem_biUnion.mpr ⟨i, hi, hm⟩
    rw [heq] at hm'
    exact notMem_erase _ _ hm'
  have low (i : I) (hi : i ∈ Y) :
      v i k < v i (f i) ∧ (∀ j ∉ Z, value v i (A j) < v i (f i)) := by
    have bound (j : I) (_hj : j ∈ Z) (g : G) (hg : g ∈ A j) :
        value v i ((A j).erase g) ≤ max (v i (f i)) (v i k) := by
      by_cases h : j = u
      · subst j
        by_contra hn
        have hle := (lt_of_not_ge hn).le
        exact reject i hi _ (erase_subset _ _) (by rw [card_erase_of_mem hg, h3])
          ⟨fun x hx => (rank.tops.price i x hx).trans ((le_max_left _ _).trans hle),
            (le_max_right _ _).trans hle⟩
      exact (a.small_head hv rank.tops.price i j (fun hj => hp j hj h) g hg).trans (le_max_left _ _)
    have hl := a.low z hv rank.tops.price (hY hi) bound
    exact ⟨hl.1, hl.2.1⟩
  have hout (i : I) (hi : i ∈ Y) (j : I) (hj : j ∉ Y) :
      value v i (A j) < v i (f i) := by
    by_cases hjz : j ∈ Z
    · have hjs : j ≠ s := fun h => hj (h.symm ▸ hs)
      have hju : j ≠ u := fun h => hj (h.symm ▸ mem_of_mem_erase huY)
      by_contra hn
      have hle := le_of_not_gt hn
      have hm : j ∈ shrinkSlots v C k A Z s u i := by
        refine mem_shrinkSlots.mpr ⟨mem_erase.mpr ⟨hjs, hjz⟩, ?_⟩
        rw [ite_eq_right hju]
        exact ⟨fun x hx => (rank.tops.price i x hx).trans hle, (low i hi).1.le.trans hle⟩
      have hm' := mem_biUnion.mpr ⟨i, hi, hm⟩
      rw [heq] at hm'
      exact hj (mem_of_mem_erase (mem_of_mem_erase hm'))
    exact (low i hi).2 j hjz
  have hproper : Y ≠ univ := by
    intro h
    obtain ⟨i, hi⟩ := hw
    exact (low i (by rw [h]; exact mem_univ _)).1.not_ge (hi _ (rank.tops.mem i))
  have hbare := (a.pure rank.tops.mem (fun i hi => (low i hi).1)
    (fun i hi j hj _ => hout i hi j hj)).card_eq
  have hc := card_sdiff_add_card_inter (Y.erase s) P
  have hs' := card_erase_add_one hs
  have hdef := rank.proper Y hproper
  have hu' : u ∈ Y.erase s ∩ P := mem_inter.mpr ⟨huY, hu⟩
  have h1 : (Y.erase s ∩ P).card = 1 := by
    have hpos := card_pos.mpr (show (Y.erase s ∩ P).Nonempty from ⟨u, hu'⟩)
    omega
  have htop : Y.image f ⊆ C \ P.biUnion A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨rank.tops.mem i, ?_⟩
    intro hm
    obtain ⟨j, hj, hfj⟩ := mem_biUnion.mp hm
    have hjy : j ∈ Y := by
      by_contra hn
      exact (hout i hi j hn).not_ge (single_le_sum (fun g _ => hv i g) hfj)
    have hjs : j ≠ s := fun e => a.hole (e ▸ hj)
    have hj' : j ∈ Y.erase s ∩ P := mem_inter.mpr ⟨mem_erase.mpr ⟨hjs, hjy⟩, hj⟩
    have hju : j = u := card_le_one_iff.mp h1.le hj' hu'
    subst j
    obtain ⟨g, hg, hne⟩ := exists_mem_ne (show 1 < (A u).card by omega) (f i)
    have hle : v i (f i) ≤ value v i {g, f i} :=
      single_le_sum (fun x _ => hv i x) (mem_insert_of_mem (mem_singleton_self _))
    exact reject i hi {g, f i} (insert_subset hg (singleton_subset_iff.mpr hfj))
      (card_pair hne) ⟨fun x hx => (rank.tops.price i x hx).trans hle, (low i hi).1.le.trans hle⟩
  have htopc := card_le_card htop
  rw [card_sdiff_of_subset (biUnion_subset_iff_forall_subset.mpr
    (fun j hj => (a.active j hj).2)), h8, h7] at htopc
  have hgap : Y.card = (Y.biUnion (eligible v C)).card + 2 := by omega
  have hmix := rank.cut.two_tops_at_noncentral hgap hs other
  omega

/-- j is a pair which will not shrink, q may be the triple itself. -/
def Before (v : I → G → ℝ) (C : Finset G) (D P : Finset I) (A : I → Finset G)
    (X : Finset G) (u : I) : Prop :=
  ∃ j ∈ P, j ≠ u ∧ Support v C D (A j) ∧ ∃ q ∈ P, q ≠ j ∧ Disjoint X (A q)

theorem shrink_exit (a : Mobile v C k s P A)
    (rank : SideRank v C D f h)
    (labels : univ.biUnion (eligible v C) = univ \ C) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8) (before : Before v C D P A X u)
    {b : I} (hb : b ∈ D) (hx : FundedPair v C b X) (hh : h ∉ X)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ D P' V, PaidFour v D P' V)
    (hu : u ∈ P) (hp : ∀ i ∈ P, i ≠ u → (A i).card = 2)
    (hs : s ∈ Z) (huz : u ∈ Z) (ht : t ∈ Z)
    (hm : Seats (shrinkSlots v C k A Z s u) (Z.erase t) (Z.erase s)) : False := by
  classical
  obtain ⟨σ, hσt, hfix, he⟩ := permute_holes hs ht hm
  have hus : u ≠ s := fun h => a.hole (h ▸ hu)
  let j := σ.symm u
  have hj : σ j = u := σ.apply_symm_apply _
  have hjt : j ≠ t := fun h => hus (hj.symm.trans ((congrArg σ h).trans hσt))
  have hjz : j ∈ Z := by
    by_contra hn
    exact hn ((hj.symm.trans (hfix _ hn)) ▸ huz)
  have hq := (mem_shrinkSlots.mp (he j hjz hjt)).2
  rw [hj, ite_eq_left rfl] at hq
  obtain ⟨Q, hQu, hQc, hQp⟩ := hq
  let V (i : I) := if i = u then Q else A i
  have hsub (i : I) : V i ⊆ A i := by
    by_cases hi : i = u
    · subst i; simpa [V] using hQu
    · simp [V, hi]
  have hact (i : I) (hi : i ∈ P) : (V i).card = 2 ∧ V i ⊆ C := by
    refine ⟨?_, (hsub _).trans (a.active i hi).2⟩
    by_cases he : i = u
    · subst i; simpa [V] using hQc
    · simpa [V, he] using hp i hi he
  have hbare (i : I) (hi : i ∉ P) : ∃ g, g ∉ C ∧ V i = {g} := by
    have hn : i ≠ u := fun h => hi (h.symm ▸ hu)
    simpa [V, hn] using a.bare i hi
  have hf (i : I) (hit : i ≠ t) : AtFloor v C k i (V (σ i)) := by
    by_cases hi : σ i = u
    · have hij := σ.injective (hi.trans hj.symm)
      subst i
      simpa [V, hj] using hQp
    rw [show V (σ i) = A (σ i) from ite_eq_right hi]
    by_cases hiz : i ∈ Z
    · have h := (mem_shrinkSlots.mp (he i hiz hit)).2
      rwa [ite_eq_right hi] at h
    · rw [hfix i hiz]
      exact (a.paid i (fun he => hiz (he.symm ▸ hs))).1
  have hpre (i : I) : i ∈ P.map σ.symm.toEmbedding ↔ σ i ∈ P := by
    constructor
    · intro hi
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hi
      simpa using hl
    · exact fun hi => mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply _⟩
  have hn : Mobile v C k t (P.map σ.symm.toEmbedding) (fun i => V (σ i)) := by
    refine ⟨by rw [card_map, a.three], by rw [hpre, hσt]; exact a.hole, a.extra, ?_,
      fun i hi => ⟨(hact _ ((hpre i).1 hi)).1.ge, (hact _ ((hpre i).1 hi)).2⟩,
      fun i hi => hbare _ (fun hh => hi ((hpre i).2 hh)), ?_, ?_, ?_⟩
    · rw [hσt]
      simpa [V, Ne.symm hus] using a.miss
    · intro g hg
      obtain ⟨i, hi⟩ := a.outside g hg
      have hiu : i ≠ u := fun h => hg ((a.active u hu).2 (h ▸ hi))
      exact ⟨σ.symm i, by simpa [V, hiu] using hi⟩
    · exact fun i l g hi hl => σ.injective (a.unique _ _ _ (hsub _ hi) (hsub _ hl))
    · intro i hit
      refine ⟨hf i hit, ?_⟩
      intro l g hg
      by_cases hl : σ l ∈ P
      · have h1 : ((V (σ l)).erase g).card = 1 := by
          rw [card_erase_of_mem hg, (hact _ hl).1]
        obtain ⟨x, hx⟩ := card_eq_one.mp h1
        have hxc := (hact _ hl).2 (mem_of_mem_erase
          (show x ∈ (V (σ l)).erase g by rw [hx]; exact mem_singleton_self _))
        simpa [hx, value] using (hf i hit).1 x hxc
      · obtain ⟨x, _, hx⟩ := hbare _ hl
        change g ∈ V (σ l) at hg
        rw [hx, mem_singleton] at hg
        simp only [hx, hg, erase_singleton]
        simpa [value] using value_nonnegative v hv i (V (σ i))
  apply bridge_exit hn rank labels hv h8 no no4 (fun i hi => (hact _ ((hpre i).1 hi)).1) hb hx hh
  obtain ⟨p,hp,hpu,hsup,q,hq,hqp,hdis⟩ := before
  refine ⟨σ.symm p,(hpre _).2 (by simpa using hp),?_,σ.symm q,(hpre _).2 (by simpa using hq),
    σ.symm.injective.ne hqp,?_⟩
  · simpa only [Equiv.apply_symm_apply,show V p = A p from ite_eq_right hpu] using hsup
  · simp only [Equiv.apply_symm_apply]
    exact Disjoint.mono_right (hsub q) hdis

theorem triple_exit (a : Mobile v C k s P A) (rank : SideRank v C D f h)
    (labels : univ.biUnion (eligible v C) = univ \ C) (other : f s ≠ h)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (hu : u ∈ P) (h3 : (A u).card = 3) (hp : ∀ i ∈ P, i ≠ u → (A i).card = 2)
    (before : Before v C D P A X u)
    (hb : b ∈ D) (hx : FundedPair v C b X) (hh : h ∉ X) : False := by
  have hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k := by
    have hk : k ∈ univ.biUnion (eligible v C) := by
      rw [labels]
      exact mem_sdiff.mpr ⟨mem_univ _,a.extra⟩
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hk
    exact ⟨i,(mem_eligible.mp hi).2⟩
  have h7 : (P.biUnion A).card = 7 := by
    rw [card_biUnion (a.disjoint P), ← add_sum_erase P (fun i => (A i).card) hu, h3,
      sum_eq_card_nsmul (b := 2) (fun i hi => hp i (mem_erase.mp hi).2 (mem_erase.mp hi).1),
      card_erase_of_mem hu, a.three]
    rfl
  obtain ⟨Z,z⟩ := a.shut hv h8 no no4
  by_cases huz : u ∈ Z
  · have hsub : Z.biUnion (shrinkSlots v C k A Z s u) ⊆ Z.erase s :=
      biUnion_subset_iff_forall_subset.mpr (fun _ _ _ hj => (mem_shrinkSlots.mp hj).1)
    obtain ⟨t,ht,hm⟩ := seats_one_vacant hsub (card_erase_add_one z.1).symm
      (fun _ hY => shrink_hall a rank other hv h8 h7 hw hu h3 hp z hY)
    exact shrink_exit a rank labels hv h8 before hb hx hh no no4 hu hp z.1 huz ht hm
  obtain ⟨hd,low⟩ := localize a rank hv h8 h7.le no no4 z
    (fun i hi hip => hp i hip (fun h => huz (h ▸ hi)))
  exact other (rank.cut.top s (located a rank hw z.1 low hd).1)

/-- With the original exterior vacancy, the inside has at least two
active holders, so one of them is not the designated triple holder. -/
theorem original_support (a : Mobile v C k s P A) (c : Cut (eligible v C) f D h)
    (out : s ∉ D) (u : I) : ∃ i ∈ P, i ≠ u ∧ Support v C D (A i) := by
  by_contra hn
  have hbare (i) (hi : i ∈ D.erase u) : i ∉ P := by
    intro hip
    obtain ⟨hiu,hid⟩ := mem_erase.mp hi
    exact hn ⟨i,hip,hiu,i,hid,(a.paid i (fun e => out (e ▸ hid))).1.1⟩
  have hsub : (D.erase u).biUnion A ⊆ D.biUnion (eligible v C) := by
    intro g hg
    obtain ⟨i,hi,hgi⟩ := mem_biUnion.mp hg
    obtain ⟨x,hx,he⟩ := a.bare _ (hbare _ hi)
    rw [he,mem_singleton] at hgi
    subst g
    have hid := mem_of_mem_erase hi
    have hp := (a.paid i (fun e => out (e ▸ hid))).1.1
    exact mem_biUnion.mpr ⟨i,hid,mem_eligible.mpr
      ⟨hx,fun g hg => by simpa [he,value] using hp g hg⟩⟩
  have hcard : ((D.erase u).biUnion A).card = (D.erase u).card := by
    rw [card_biUnion (a.disjoint _),sum_eq_card_nsmul (b := 1)]
    · simp
    · intro j hj
      obtain ⟨x,_,hx⟩ := a.bare _ (hbare _ hj)
      rw [hx,card_singleton]
  have hg := c.gap
  have hle := card_le_card hsub
  rw [hcard] at hle
  by_cases hu : u ∈ D
  · rw [card_erase_of_mem hu] at hle; omega
  · rw [erase_eq_of_notMem hu] at hle; omega

#print axioms shrink_hall
#print axioms shrink_exit
#print axioms triple_exit
#print axioms original_support
end EFXNPlusFive.OneSide.MobileSide
