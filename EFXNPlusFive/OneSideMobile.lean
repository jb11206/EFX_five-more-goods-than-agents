import EFXNPlusFive.OneSideQuartet
import EFXNPlusFive.MobileTriple

/-!
# Localising the mobile singleton construction

The repacking argument of MobileBasis and MobileRepack is used only
when the low side misses at least one row in the one-sided block D.
We spell out this local version to avoid assuming the global Rank. Its
other side has a real occupied packet in D, forcing the vacancy into D.
-/
namespace EFXNPlusFive.OneSide.MobileSide
open Finset Matching PaidFour TwoTops FreeHole

variable {I G : Type*} [Fintype G] [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C : Finset G} {k h : G} {s u t : I}
    {P Z R H D Y : Finset I} {A B : I → Finset G} {f b : I → G}

theorem basis (a : Mobile v C k s P A)
    (rank : SideRank v C D f h) (hm : ¬ D ⊆ Z) (hv : ∀ i g, 0 ≤ v i g)
    (hs : s ∈ Z)
    (low : FreeHole.Low v k f A Z) :
    ∃ H b, Basis v C k f A Z H b ∧ H.card + (P \ Z).card = 4 := by
  classical
  let N := eligible v C
  let T := Z.biUnion N
  have hp := a.pure rank.tops.mem low.cheap (fun i hi j hj _ => low.reject i hi j hj)
  have hs0 : Seats (withTop N f) (Z.erase s \ P) T := by
    obtain ⟨p, hi, he, him⟩ := hp
    exact ⟨p, hi, fun i => mem_insert_of_mem (he _), him⟩
  obtain ⟨Q, hTQ, q, hq, hqe, him⟩ := (rank.augment hm).extend_seats hs0
    (sdiff_subset.trans (erase_subset s Z))
  let b (i : I) := if hi : i ∈ Z then q ⟨i,hi⟩ else f i
  have hb (i : I) (hi : i ∈ Z) : b i = q ⟨i, hi⟩ := dite_eq_left hi
  have hinj : Set.InjOn b (↑Z : Set I) := by
    intro i hi j hj he
    rw [hb i hi, hb j hj] at he
    exact congrArg Subtype.val (hq he)
  have hel (i : I) (hi : i ∈ Z) : b i = f i ∨ b i ∈ N i := by
    rw [hb i hi]
    exact mem_insert.mp (hqe ⟨i,hi⟩)
  have hprice (i : I) (hi : i ∈ Z) : v i (f i) ≤ v i (b i) := by
    rcases hel i hi with he | he
    · rw [he]
    · exact (mem_eligible.mp he).2 _ (rank.tops.mem i)
  have hbk (i : I) (hi : i ∈ Z) : b i ≠ k :=
    fun he => (low.cheap i hi).not_ge (he ▸ hprice i hi)
  let H := Z.filter (fun i => b i ∈ C)
  have hH (i : I) : i ∈ H ↔ i ∈ Z ∧ b i ∈ C := mem_filter
  have hsub : H ⊆ Z := filter_subset _ _
  have hT (x : G) (hx : x ∈ T) : ∃ i ∈ Z, b i = x := by
    have hm := hTQ hx
    rw [← him] at hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact ⟨i.1, i.2, hb i.1 i.2⟩
  refine ⟨H, b, ⟨hsub, hinj, ?_, hprice, ?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [mem_insert, hH, hbk i hi, hi, false_or, true_and]
  · intro i hi j hj hm
    exact (low.reject i hi j hj).not_ge ((hprice i hi).trans
      (single_le_sum (fun g _ => hv i g) hm))
  · intro x hx i hi hxi
    apply hT
    have hnp : i ∉ P := fun h => hx (mem_insert_of_mem ((a.active i h).2 hxi))
    have his : i ≠ s := by
      intro he
      rw [he, a.miss, mem_singleton] at hxi
      exact hx (hxi.symm ▸ mem_insert_self _ _)
    obtain ⟨g, hg, hg'⟩ := a.bare i hnp
    rw [hg', mem_singleton] at hxi
    subst x
    exact mem_biUnion.mpr ⟨i, hi, mem_eligible.mpr ⟨hg, fun y hy => by
      simpa [hg', value] using (a.paid i his).1.1 y hy⟩⟩
  · have hsingle : (Z \ H).image b = T := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        obtain ⟨hiz, hih⟩ := mem_sdiff.mp hi
        exact mem_biUnion.mpr ⟨i, hiz, (hel i hiz).resolve_left (fun he =>
          hih ((hH i).2 ⟨hiz, he.symm ▸ rank.tops.mem i⟩))⟩
      · intro hx
        obtain ⟨i, hi, he⟩ := hT x hx
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
        refine mem_image.mpr ⟨i, mem_sdiff.mpr ⟨hi, ?_⟩, he⟩
        exact fun hh => (mem_eligible.mp hj).1 (he ▸ ((hH i).1 hh).2)
    have hzs : (Z \ H).card = (Z.erase s \ P).card := by
      rw [← card_image_of_injOn (hinj.mono (show (↑(Z \ H) : Set I) ⊆ ↑Z from
        fun _ hi => (mem_sdiff.mp hi).1)), hsingle]
      exact hp.card_eq.symm
    have hswap : (Z.erase s) ∩ P = P ∩ Z := by
      ext i
      rw [mem_inter, mem_erase, mem_inter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
        ⟨⟨fun e => a.hole (e ▸ h.1), h.2⟩, h.1⟩⟩
    have h1 := card_sdiff_add_card_eq_card hsub
    have h2 := card_sdiff_add_card_inter (Z.erase s) P
    rw [hswap] at h2
    have h3 := card_sdiff_add_card_inter P Z
    have h4 := card_erase_add_one hs
    have h5 := a.three
    omega

theorem repack (a : Mobile v C k s P A)
    (rank : SideRank v C D f h) (hm : ¬ D ⊆ Z) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8) (h7 : (P.biUnion A).card ≤ 7)
    (hs : s ∈ Z)
    (low : FreeHole.Low v k f A Z)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) : False := by
  obtain ⟨H, b, base, hnum⟩ := basis a rank hm hv hs low
  obtain ⟨p, hinj, hpad⟩ := a.pads h8 h7 hs base hnum
  let D := insert k C
  let R := H ∪ (P \ Z)
  let X (i : I) := if i ∈ Z then (if i ∈ H then {b i, p i} else {b i}) else A i
  have hex (i : I) (hi : i ∉ Z) : X i = A i := ite_eq_right hi
  have hin (i : I) (hi : i ∈ Z) (g : G) :
      g ∈ X i ↔ g = b i ∨ i ∈ H ∧ g = p i := by
    by_cases hm : i ∈ H <;> simp [X, hi, hm]
  have hbi (i : I) (hi : i ∈ Z) : b i ∈ X i := (hin i hi _).2 (Or.inl rfl)
  have hr (i : I) (hi : i ∈ H) : (X i).card = 2 ∧ X i ⊆ D := by
    have hz := base.sub hi
    have hne := Ne.symm ((hpad i hi).2.2 i hz)
    have hx : X i = {b i, p i} := by simp [X, hi, hz]
    rw [hx]
    exact ⟨card_pair hne, insert_subset ((base.active i hz).2 hi)
      (singleton_subset_iff.mpr (hpad i hi).1)⟩
  have hbare (i : I) (hi : i ∉ R) : ∃ g, g ∉ D ∧ X i = {g} := by
    by_cases hz : i ∈ Z
    · have hn : i ∉ H := fun h => hi (mem_union_left _ h)
      exact ⟨b i, fun hb => hn ((base.active i hz).1 hb), by simp [X, hz, hn]⟩
    have hn : i ∉ P := fun h => hi (mem_union_right _ (mem_sdiff.mpr ⟨h, hz⟩))
    obtain ⟨q, hq, hb⟩ := a.bare i hn
    have his : i ≠ s := fun he => hz (he.symm ▸ hs)
    have hk : q ≠ k := by
      intro he
      exact a.no_k his (by rw [hb, he]; exact mem_singleton_self _)
    exact ⟨q, fun hm => (mem_insert.mp hm).elim hk hq, (hex i hz).trans hb⟩
  have hcross (i : I) (hi : i ∈ Z) (j : I) (hj : j ∉ Z) (g : G)
      (hg : g ∈ X i) (hg' : g ∈ X j) : False := by
    rw [hex j hj] at hg'
    rcases (hin i hi g).1 hg with rfl | ⟨hm, rfl⟩
    · exact base.separate i hi j hj hg'
    · exact (hpad i hm).2.1 j hj hg'
  have hpay (i : I) (g : G) (hg : g ∈ D) : v i g ≤ value v i (X i) := by
    by_cases hi : i ∈ Z
    · apply le_trans _ ((base.priced i hi).trans
        (single_le_sum (fun q _ => hv i q) (hbi i hi)))
      rcases mem_insert.mp hg with rfl | hm
      · exact (low.cheap i hi).le
      · exact rank.tops.price i g hm
    rw [hex _ hi]
    have hp := (a.paid i (fun he => hi (he.symm ▸ hs))).1
    rcases mem_insert.mp hg with rfl | hm
    · exact hp.2
    · exact hp.1 _ hm
  have h9 : D.card = 9 := by unfold D; rw [card_insert_of_notMem a.extra, h8]
  have h4 : R.card = 4 := by
    have hd : Disjoint H (P \ Z) :=
      disjoint_left.mpr fun {_} hh hp => (mem_sdiff.mp hp).2 (base.sub hh)
    unfold R
    rw [card_union_of_disjoint hd, hnum]
  refine four_exit (B := X) h9 h4 ?_ hbare ?_ ?_ hpay ?_ no no4
  · intro i hi
    rcases mem_union.mp hi with hm | hm
    · exact ⟨(hr i hm).1.ge, (hr i hm).2⟩
    · rw [hex i (mem_sdiff.mp hm).2]
      have ha := a.active _ (mem_sdiff.mp hm).1
      exact ⟨ha.1, ha.2.trans (subset_insert _ _)⟩
  · intro g hg
    obtain ⟨i, hi⟩ := a.outside g (fun hm => hg (mem_insert_of_mem hm))
    by_cases hz : i ∈ Z
    · obtain ⟨j, hj, he⟩ := base.retain g hg i hz hi
      exact ⟨j, he ▸ hbi j hj⟩
    · exact ⟨i, by rwa [hex i hz]⟩
  · intro i j g hi hj
    by_cases hiz : i ∈ Z
    · by_cases hjz : j ∈ Z
      · rcases (hin i hiz g).1 hi with hi | ⟨hmi, hi⟩ <;>
          rcases (hin j hjz g).1 hj with hj | ⟨hmj, hj⟩
        · exact base.injective hiz hjz (hi.symm.trans hj)
        · exact ((hpad j hmj).2.2 i hiz (hj.symm.trans hi)).elim
        · exact ((hpad i hmi).2.2 j hjz (hi.symm.trans hj)).elim
        · exact hinj hmi hmj (hi.symm.trans hj)
      · exact (hcross i hiz j hjz g hi hj).elim
    · by_cases hjz : j ∈ Z
      · exact (hcross j hjz i hiz g hj hi).elim
      · rw [hex i hiz] at hi
        rw [hex j hjz] at hj
        exact a.unique _ _ g hi hj
  · intro i j g hg
    by_cases hjz : j ∈ Z
    · by_cases hj : j ∈ H
      · have hc : ((X j).erase g).card = 1 := by
          rw [card_erase_of_mem hg, (hr _ hj).1]
        obtain ⟨x, hx⟩ := card_eq_one.mp hc
        have hm : x ∈ X j := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _)
        simpa only [hx, value, sum_singleton] using hpay i x ((hr _ hj).2 hm)
      · have hb : X j = {b j} := by simp [X, hjz, hj]
        rw [hb, mem_singleton] at hg
        rw [hb, hg, erase_singleton]
        simpa [value] using value_nonnegative v hv i (X i)
    rw [hex j hjz] at hg ⊢
    by_cases hiz : i ∈ Z
    · exact (low.heads i hiz j g hg).trans
        (hpay i (f i) (mem_insert_of_mem (rank.tops.mem i)))
    · rw [hex i hiz]
      exact (a.paid i (fun he => hiz (he.symm ▸ hs))).2 j g hg


/-- The shut set containing D would demand at least two active bodies
from D unless the vacancy itself were inside D. In fact it has at most
one occupied active seat in all. -/
theorem located (a : Mobile v C k s P A) (rank : SideRank v C D f h)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k)
    (hs : s ∈ Z) (low : FreeHole.Low v k f A Z) (hd : D ⊆ Z) :
    s ∈ D ∧ (D ∩ P).card = 1 ∧ Z ∩ P = D ∩ P ∧
      (D.erase s \ P).biUnion A = D.biUnion (eligible v C) := by
  have hpr : Z ≠ univ := by
    intro he
    obtain ⟨i,hi⟩ := hw
    exact (low.cheap i (by rw [he]; exact mem_univ _)).not_ge (hi _ (rank.tops.mem i))
  have hp := (a.pure rank.tops.mem low.cheap (fun i hi j hj _ => low.reject i hi j hj)).card_eq
  have hnum := rank.proper Z hpr
  have hinter (X : Finset I) : X.erase s ∩ P = X ∩ P := by
    ext i
    simp only [mem_inter,mem_erase]
    exact ⟨fun hi => ⟨hi.1.2,hi.2⟩,fun hi =>
      ⟨⟨fun e => a.hole (e ▸ hi.2),hi.1⟩,hi.2⟩⟩
  have hc := card_sdiff_add_card_inter (Z.erase s) P
  rw [hinter] at hc
  have hz := card_erase_add_one hs
  have hle : (Z ∩ P).card ≤ 1 := by omega
  have hsub : (D.erase s \ P).biUnion A ⊆ D.biUnion (eligible v C) := by
    intro g hg
    obtain ⟨i,hi,hgi⟩ := mem_biUnion.mp hg
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    obtain ⟨q,hq,he⟩ := a.bare _ hn
    rw [he,mem_singleton] at hgi
    subst g
    exact mem_biUnion.mpr ⟨i,hi,mem_eligible.mpr
      ⟨hq,fun x hx => by simpa [he,value] using (a.paid i hne).1.1 x hx⟩⟩
  have hcard : ((D.erase s \ P).biUnion A).card = (D.erase s \ P).card := by
    rw [card_biUnion (a.disjoint _),sum_eq_card_nsmul (b := 1)]
    · simp
    · intro i hi
      obtain ⟨g,_,he⟩ := a.bare _ (mem_sdiff.mp hi).2
      rw [he,card_singleton]
  have hb := card_le_card hsub
  have hdc := card_sdiff_add_card_inter (D.erase s) P
  rw [hinter] at hdc
  have hdz : D ∩ P ⊆ Z ∩ P := inter_subset_inter_right hd
  have hdz' := card_le_card hdz
  have hgap := rank.cut.gap
  have hsD : s ∈ D := by
    by_contra hn
    have h1 := congrArg Finset.card (erase_eq_of_notMem hn)
    omega
  have h1 := card_erase_add_one hsD
  exact ⟨hsD,by omega,(eq_of_subset_of_card_le hdz (by omega)).symm,
    eq_of_subset_of_card_le hsub (by omega)⟩

theorem localize (a : Mobile v C k s P A) (rank : SideRank v C D f h)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8) (h7 : (P.biUnion A).card ≤ 7)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (z : Shut v C k s A Z) (hs : ∀ i ∈ Z, i ∈ P → (A i).card = 2) :
    D ⊆ Z ∧ FreeHole.Low v k f A Z := by
  have hl (i : I) (hi : i ∈ Z) := a.low z hv rank.tops.price hi (fun j hj g hg =>
    (a.small_head hv rank.tops.price i j (hs j hj) g hg).trans (le_max_left _ _))
  have low : FreeHole.Low v k f A Z :=
    ⟨fun _ hi => (hl _ hi).1,fun _ hi => (hl _ hi).2.1,fun _ hi => (hl _ hi).2.2⟩
  exact ⟨by_contra (fun hm => repack a rank hm hv h8 h7 z.1 low no no4),low⟩

theorem pairs_exit (a : Mobile v C k s P A) (rank : SideRank v C D f h) (out : s ∉ D)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8) (hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X)
    (hp : ∀ i ∈ P, (A i).card = 2) : False := by
  obtain ⟨Z,z⟩ := a.shut hv h8 no no4
  have h7 : (P.biUnion A).card ≤ 7 := by
    rw [card_biUnion (a.disjoint P),sum_eq_card_nsmul hp,a.three]
    simp
  obtain ⟨hd,low⟩ := localize a rank hv h8 h7 no no4 z (fun i _ hi => hp i hi)
  exact out (located a rank hw z.1 low hd).1

#print axioms repack
#print axioms located
#print axioms pairs_exit
end EFXNPlusFive.OneSide.MobileSide
