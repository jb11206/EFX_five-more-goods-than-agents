import EFXNPlusFive.ThreeInventory
import EFXNPlusFive.RankSplit

/-! The deficiency-three cutoff in a proper set is a physical consequence
of a paid 222 or 322 inventory, not an extra matching assumption. -/
namespace EFXNPlusFive.PaidThree
open Finset EFXNPlusFive.Matching EFXNPlusFive.PaidFour

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {C : Finset G} {P : Finset I} {B : I → Finset G}
variable (u : PaidThree v C P B)
include u

theorem pure_seats : Seats (eligible v C) (univ \ P) (univ \ C) := by
  classical
  let f : ↥(univ \ P) → G := fun i =>
    Classical.choose (u.bare i.1 (mem_sdiff.mp i.2).2)
  have hf (i : ↥(univ \ P)) : f i ∉ C ∧ B i.1 = {f i} :=
    Classical.choose_spec (u.bare i.1 (mem_sdiff.mp i.2).2)
  have hfm (i : ↥(univ \ P)) : f i ∈ B i.1 := by rw [(hf i).2]; exact mem_singleton_self _
  refine ⟨f,?_,?_,?_⟩
  · intro i j he
    exact Subtype.ext (u.unique i.1 j.1 (f i) (hfm i) (he.symm ▸ hfm j))
  · intro i
    exact mem_eligible.mpr ⟨(hf i).1, fun g hg => by
      simpa [(hf i).2,value] using u.paid i.1 g hg⟩
  · ext q
    constructor
    · rintro hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact mem_sdiff.mpr ⟨mem_univ _,(hf i).1⟩
    · intro hq
      have hn := (mem_sdiff.mp hq).2
      obtain ⟨i,hi⟩ := u.outside q hn
      have hip : i ∉ P := fun h => hn ((u.active i h).2 hi)
      let j : ↥(univ \ P) := ⟨i,mem_sdiff.mpr ⟨mem_univ _,hip⟩⟩
      refine mem_image.mpr ⟨j,mem_attach _ _,?_⟩
      have hj := (hf j).2
      change B i = {f j} at hj
      rw [hj,mem_singleton] at hi
      exact hi.symm

theorem eligible_union : (univ : Finset I).biUnion (eligible v C) = (univ \ C) := by
  apply Subset.antisymm
  · intro g hg
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hg
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_eligible.mp hi).1⟩
  · exact u.pure_seats.packets_subset.trans
      (biUnion_subset_biUnion_of_subset_left _ (subset_univ _))

theorem pure_card : (univ : Finset I).card = (univ \ C).card + 3 := by
  have hseat := u.pure_seats.card_eq
  have hrows := card_sdiff_add_card_eq_card (subset_univ P)
  have hp := u.three
  omega

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem reseat (σ : Equiv.Perm I) (hp : ∀ i, σ i ∈ P ↔ i ∈ P)
    (hu : ∀ i, value v i (B i) ≤ value v i (B (σ i))) :
    PaidThree v C P (fun i => B (σ i)) := by
  refine ⟨u.three,fun i hi => u.active (σ i) ((hp i).2 hi),
    fun i hi => u.bare _ (fun h => hi ((hp i).1 h)), ?_,?_,?_,?_⟩
  · intro g hg
    obtain ⟨i,hi⟩ := u.outside g hg
    exact ⟨σ.symm i,by simpa using hi⟩
  · exact fun i j g hi hj => σ.injective (u.unique _ _ g hi hj)
  · exact fun i g hg => (u.paid i g hg).trans (hu i)
  · intro _ i j g hg
    exact (u.efx i (σ j) g hg).trans (hu i)

omit [Fintype G] [DecidableEq G] in
/-- A nonempty exterior of bare labels that isn't envied from inside has
a bare source after a weakly improving permutation of its actual receipts.
Here the source is at its new owner, not at its old row. -/
theorem reseat_exterior (O : Finset I) (hne : O.Nonempty)
    (hbare : ∀ j ∈ O, j ∉ P)
    (hguard : ∀ i ∉ O, ∀ j ∈ O, value v i (B j) ≤ value v i (B i)) :
    ∃ σ : Equiv.Perm I, ∃ s ∉ P,
      PaidThree v C P (fun i => B (σ i)) ∧
      ∀ i, value v i (B (σ s)) ≤ value v i (B (σ i)) := by
  obtain ⟨σ,hfix,hgain,s,hs,hsrc⟩ :=
    Exterior.exists_source_perm O hne (fun i j => value v i (B j))
  have hfixP (i : I) (hi : i ∈ P) : σ i = i := hfix i (fun ho => hbare i ho hi)
  have hperm (i : I) : σ i ∈ P ↔ i ∈ P := by
    constructor
    · intro hh
      have he : σ i = i := σ.injective (hfixP _ hh)
      rwa [he] at hh
    · intro hi
      rwa [hfixP _ hi]
  refine ⟨σ,σ.symm s,fun hp => hbare s hs (by simpa using (hperm _).2 hp),
    u.reseat σ hperm hgain,?_⟩
  intro i
  rw [σ.apply_symm_apply]
  by_cases hi : i ∈ O
  · exact hsrc i hi
  · exact (hguard i hi s hs).trans (hgain i)

omit [Fintype I] in
theorem saturation (D : Finset I)
    (hD : (D.biUnion (eligible v C)).card + 3 ≤ D.card) :
    P ⊆ D ∧ (D \ P).biUnion B = D.biUnion (eligible v C) := by
  classical
  have hdis : (↑(D \ P) : Set I).PairwiseDisjoint B := by
    intro i _ j _ hij
    exact disjoint_left.mpr (fun {g} hi hj => hij (u.unique i j g hi hj))
  have hcardbare : ((D \ P).biUnion B).card = (D \ P).card := by
    rw [card_biUnion hdis, sum_eq_card_nsmul (b := 1)]
    · simp
    · intro i hi
      obtain ⟨q, _, he⟩ := u.bare i (mem_sdiff.mp hi).2
      simp [he]
  have hsub : (D \ P).biUnion B ⊆ D.biUnion (eligible v C) := by
    intro g hg
    obtain ⟨i,hi,hig⟩ := mem_biUnion.mp hg
    obtain ⟨q,hq,hb⟩ := u.bare i (mem_sdiff.mp hi).2
    rw [hb,mem_singleton] at hig
    subst g
    refine mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,
      mem_eligible.mpr ⟨hq,fun k hk => ?_⟩⟩
    simpa [hb,value] using u.paid i k hk
  have hc := card_sdiff_add_card_inter D P
  have hp := u.three
  have hc2 := card_le_card (show D ∩ P ⊆ P from inter_subset_right)
  have hc3 := card_le_card hsub
  have hpeq : D ∩ P = P := eq_of_subset_of_card_le inter_subset_right (by omega)
  refine ⟨?_,eq_of_subset_of_card_le hsub (by omega)⟩
  intro i hi
  exact (mem_inter.mp (show i ∈ D ∩ P by rwa [hpeq])).1

/-- Either a bare append completes or it makes a paid four-pair inventory.
The former requires that the named spare is the only unused good; the
latter requires that all three active packets are pairs. -/
theorem proper_defect_two
    (hv : ∀ i g, 0 ≤ v i g)
    (hfail : ¬∃ a : OwnerMap I G, IsEFX v a)
    (hnoFour : ¬∃ C' P' B', PaidFour v C' P' B')
    {x : G} (hx : x ∈ C) (hfree : ∀ i, x ∉ B i)
    (hmode : (∀ g, g ≠ x → ∃ i, g ∈ B i) ∨ ∀ i ∈ P, (B i).card = 2)
    {D : Finset I} (hne : D ≠ univ) :
    D.card ≤ (D.biUnion (eligible v C)).card + 2 := by
  by_contra! hfailD
  obtain ⟨hP, hB⟩ := u.saturation D (by omega)
  have hneO : Dᶜ.Nonempty := by
    obtain ⟨j,_,hj⟩ := (ssubset_iff_of_subset (subset_univ D)).mp
      (ssubset_of_subset_of_ne (subset_univ D) hne)
    exact ⟨j,mem_compl.mpr hj⟩
  have hbare (j : I) (hj : j ∈ Dᶜ) : j ∉ P :=
    fun hh => mem_compl.mp hj (hP hh)
  have hguard (i : I) (hi : i ∉ Dᶜ) (j : I) (hj : j ∈ Dᶜ) :
      value v i (B j) ≤ value v i (B i) := by
    by_contra! hlt
    obtain ⟨q,hq,hjb⟩ := u.bare j (hbare j hj)
    have hiD : i ∈ D := by simpa using hi
    have hqval : value v i (B i) ≤ v i q := by
      simpa [hjb,value] using hlt.le
    have hn : q ∈ D.biUnion (eligible v C) :=
      mem_biUnion.mpr ⟨i,hiD,mem_eligible.mpr ⟨hq,fun g hg => (u.paid i g hg).trans hqval⟩⟩
    rw [← hB] at hn
    obtain ⟨k,hk,hqk⟩ := mem_biUnion.mp hn
    have hjk := u.unique j k q (by rw [hjb]; exact mem_singleton_self _) hqk
    exact (mem_compl.mp hj) (hjk.symm ▸ (mem_sdiff.mp hk).1)
  obtain ⟨σ,s,hs,hnew,hsrc⟩ := u.reseat_exterior Dᶜ hneO hbare hguard
  have hfree' (i : I) : x ∉ B (σ i) := hfree (σ i)
  rcases hmode with hcov | hpair
  · apply hfail
    apply hnew.bare_exit_of_one_spare hv hx hfree' _ hs hsrc
    intro g hg
    obtain ⟨i,hi⟩ := hcov g hg
    exact ⟨σ.symm i,by simpa using hi⟩
  · apply hnoFour
    -- The exterior permutation fixes all active rows, since it never
    -- touches an original active row. For sizes we can instead infer
    -- 222 from the unchanged multiset of the active packets.
    have hpair' (i : I) (hi : i ∈ P) : (B (σ i)).card = 2 := by
      apply hpair
      by_contra hp
      obtain ⟨q,_,he⟩ := u.bare (σ i) hp
      have hc := (hnew.active i hi).1
      change 2 ≤ (B (σ i)).card at hc
      rw [he,card_singleton] at hc
      omega
    obtain ⟨q,_,A,hA⟩ := hnew.bare_exit_of_three_pairs hv hpair' hx hfree' hs hsrc
    exact ⟨insert q C,insert s P,A,hA⟩

/-- [1360] applied to the actual 222/322 inventory. The four outcomes
are exact matching alternatives, not assertions that each is yet closed. -/
theorem entry_rank_split
    (hv : ∀ i g, 0 ≤ v i g)
    (hfail : ¬∃ a : OwnerMap I G, IsEFX v a)
    (hnoFour : ¬∃ C' P' B', PaidFour v C' P' B')
    {x : G} (hx : x ∈ C) (hfree : ∀ i, x ∉ B i)
    (hmode : (∀ g, g ≠ x → ∃ i, g ∈ B i) ∨ ∀ i ∈ P, (B i).card = 2)
    (f : I → G) (hf : ∀ i, f i ∈ C) :
    RankSplit.ThreeEntrance (eligible v C) f univ (univ \ C) ∨
      (univ.image f).card = 1 ∨
      (∃ D ⊂ univ, (D.image f).card = 1 ∧ D.card = (D.biUnion (eligible v C)).card + 2) ∨
      RankSplit.TwoFlexible (eligible v C) f univ (univ \ C) := by
  apply RankSplit.classify u.pure_seats (subset_univ _) u.eligible_union u.pure_card
  · apply disjoint_left.mpr
    intro g hS htop
    obtain ⟨i,_,rfl⟩ := mem_image.mp htop
    exact (mem_sdiff.mp hS).2 (hf i)
  · exact fun _ hD => u.proper_defect_two hv hfail hnoFour hx hfree hmode hD.ne

#print axioms entry_rank_split
#print axioms proper_defect_two
end EFXNPlusFive.PaidThree
