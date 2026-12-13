import EFXNPlusFive.MobileBasis

/-!
# Attach the exact number of active pads on a low side

The exterior keeps every actual receipt and every price comparison.
A matched inside top receives one previously unused label of C+k.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops

variable {I G : Type*} [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {k : G} {P Z H : Finset I}
  {A : I → Finset G} {s : I} {f b : I → G}

theorem Mobile.pads (a : Mobile v C k s P A)
    (h8 : C.card = 8) (h7 : (P.biUnion A).card ≤ 7) (hs : s ∈ Z)
    (base : Basis v C k f A Z H b) (hnum : H.card + (P \ Z).card = 4) :
    ∃ p : I → G, Set.InjOn p (↑H : Set I) ∧
      ∀ i ∈ H, p i ∈ insert k C ∧ (∀ j ∉ Z, p i ∉ A j) ∧ ∀ j ∈ Z, p i ≠ b j := by
  let D := insert k C
  let T := (P \ Z).biUnion A
  have hT : T ⊆ D := biUnion_subset_iff_forall_subset.mpr fun j hj =>
    (a.active j (mem_sdiff.mp hj).1).2.trans (subset_insert _ _)
  have hTcard : T.card + 2 * (P ∩ Z).card ≤ 7 := by
    have hsum : (∑ j ∈ P \ Z, (A j).card) + (∑ j ∈ P ∩ Z, (A j).card) =
        ∑ j ∈ P, (A j).card := by
      rw [← sum_union (disjoint_sdiff_inter P Z), sdiff_union_inter]
    have hinner : (∑ _j ∈ P ∩ Z, 2 : ℕ) ≤ ∑ j ∈ P ∩ Z, (A j).card :=
      sum_le_sum fun j hj => (a.active j (mem_inter.mp hj).1).1
    have hmin : 2 * (P ∩ Z).card ≤ ∑ j ∈ P ∩ Z, (A j).card := by
      simpa [Nat.mul_comm] using hinner
    rw [card_biUnion (a.disjoint _)] at h7
    unfold T
    rw [card_biUnion (a.disjoint _)]
    omega
  have hbs : H.image b ⊆ D \ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨(base.active _ (base.sub hi)).2 hi, ?_⟩
    intro hm
    obtain ⟨j, hj, hji⟩ := mem_biUnion.mp hm
    exact base.separate _ (base.sub hi) j (mem_sdiff.mp hj).2 hji
  let V := (D \ T) \ H.image b
  have hle : H.card ≤ V.card := by
    have hbi : Set.InjOn b (↑H : Set I) := base.injective.mono (fun _ hi => base.sub hi)
    have hd : D.card = 9 := by unfold D; rw [card_insert_of_notMem a.extra, h8]
    have hc := card_sdiff_add_card_inter P Z
    have hp := a.three
    have h1 := card_sdiff_add_card_eq_card hT
    have h2 := card_sdiff_add_card_eq_card hbs
    rw [card_image_of_injOn hbi] at h2
    unfold V
    omega
  have hcount : Fintype.card ↥H ≤ Fintype.card ↥V := by
    simpa only [Fintype.card_coe] using hle
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcount
  let p (i : I) := if hi : i ∈ H then (e ⟨i,hi⟩).1 else k
  have he (i : I) (hi : i ∈ H) : p i = (e ⟨i,hi⟩).1 := dite_eq_left hi
  refine ⟨p, ?_, ?_⟩
  · intro i hi j hj heq
    rw [he i hi, he j hj] at heq
    exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  · intro i hi
    have hm : p i ∈ V := by rw [he i hi]; exact (e ⟨i,hi⟩).2
    obtain ⟨hdt, hnb⟩ := mem_sdiff.mp hm
    obtain ⟨hd, hnt⟩ := mem_sdiff.mp hdt
    refine ⟨hd, ?_, ?_⟩
    · intro j hj hg
      have hne : j ≠ s := fun heq => hj (heq.symm ▸ hs)
      have hpc : p i ∈ C := (mem_insert.mp hd).resolve_left
        (fun heq => a.no_k hne (heq ▸ hg))
      exact hnt (mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨(a.index hg).1 hpc, hj⟩, hg⟩)
    · intro j hj heq
      have hbj : b j ∈ D := heq ▸ hd
      exact hnb (mem_image.mpr ⟨j, (base.active _ hj).1 hbj, heq.symm⟩)


variable [Fintype I] [Fintype G]

theorem Mobile.repack (a : Mobile v C k s P A)
    (rank : Rank v C f) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8) (h7 : (P.biUnion A).card ≤ 7)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k) (hs : s ∈ Z)
    (low : Low v k f A Z)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) : False := by
  obtain ⟨H, b, base, hnum⟩ := a.basis rank hv hw hs low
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
      · exact rank.top i g hm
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
        (hpay i (f i) (mem_insert_of_mem (rank.mark i)))
    · rw [hex i hiz]
      exact (a.paid i (fun he => hiz (he.symm ▸ hs))).2 j g hg

/-- In particular an omitted pure label is impossible with three paid
pairs, or when every packet of the closed side is small. -/
theorem Mobile.small_exit (a : Mobile v C k s P A)
    (rank : Rank v C f) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8) (h7 : (P.biUnion A).card ≤ 7)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (z : Shut v C k s A Z) (hs : ∀ i ∈ Z, i ∈ P → (A i).card = 2) : False := by
  have hl (i : I) (hi : i ∈ Z) := a.low z hv rank.top hi (fun j hj g hg =>
    (a.small_head hv rank.top i j (hs j hj) g hg).trans (le_max_left _ _))
  exact a.repack rank hv h8 h7 hw z.1
    ⟨fun _ hi => (hl _ hi).1, fun _ hi => (hl _ hi).2.1, fun _ hi => (hl _ hi).2.2⟩ no no4

theorem Mobile.pairs_exit (a : Mobile v C k s P A)
    (rank : Rank v C f) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8) (hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (hp : ∀ i ∈ P, (A i).card = 2) : False := by
  obtain ⟨Z, z⟩ := a.shut hv h8 no no4
  have h7 : (P.biUnion A).card ≤ 7 := by
    rw [card_biUnion (a.disjoint P), sum_eq_card_nsmul hp, a.three]
    simp
  exact a.small_exit rank hv h8 h7 hw no no4 z (fun i _ hi => hp i hi)

#print axioms Mobile.pads
#print axioms Mobile.repack
#print axioms Mobile.small_exit
#print axioms Mobile.pairs_exit
end EFXNPlusFive.FreeHole
