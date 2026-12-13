import EFXNPlusFive.FreeTerminal

/-!
# Local seats when the only released active packet is the pool

A restricted search is made entirely on Z. It uses the old two pairs
and the actual initial triple U, with the fourth atom d kept separate.
Outside rows do not have to buy a new price: their old singleton
receipts will stay put. The interior construction saves exactly one
active pad for one of those singletons.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U L M : Finset G} {P Z Y R T : Finset I}
  {s r t : I} {A N B : I → Finset G} {f : I → G} [DecidableEq G] [DecidableEq I]

theorem fuse (a : Filled v C U Y L) (b : Filled v C U R M)
    (hy : Disjoint Y R) (hl : Disjoint L M) : Filled v C U (Y ∪ R) (L ∪ M) := by
  obtain ⟨A, ha, hca, hua⟩ := a
  obtain ⟨B, hb, hcb, hub⟩ := b
  let D (i : ↥(Y ∪ R)) := if hi : i.1 ∈ Y then A ⟨i.1, hi⟩
    else B ⟨i.1, (mem_union.mp i.2).resolve_left hi⟩
  have hd (i : ↥Y) : D ⟨i.1, mem_union_left _ i.2⟩ = A i := by simp [D, i.2]
  have he (i : ↥R) : D ⟨i.1, mem_union_right _ i.2⟩ = B i := by
    have hi := disjoint_right.mp hy i.2
    simp [D, hi]
  have hsep (i : ↥Y) (j : ↥R) (g : G) (hi : g ∈ A i) (hj : g ∈ B j) : False :=
    disjoint_left.mp hl ((hca g).2 ⟨i, hi⟩) ((hcb g).2 ⟨j, hj⟩)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i
    unfold D
    split
    · exact ha _
    · exact hb _
  · intro g
    constructor
    · intro hg
      rcases mem_union.mp hg with hg | hg
      · obtain ⟨i, hi⟩ := (hca g).1 hg
        exact ⟨_, (hd i).symm ▸ hi⟩
      · obtain ⟨i, hi⟩ := (hcb g).1 hg
        exact ⟨_, (he i).symm ▸ hi⟩
    · rintro ⟨i, hi⟩
      unfold D at hi
      split at hi
      · exact mem_union_left _ ((hca _).2 ⟨_, hi⟩)
      · exact mem_union_right _ ((hcb _).2 ⟨_, hi⟩)
  · intro i j g hi hj
    unfold D at hi hj
    split at hi <;> split at hj
    · exact Subtype.ext (congrArg (fun k : ↥Y => k.1) (hua _ _ g hi hj))
    · exact (hsep _ _ g hi hj).elim
    · exact (hsep _ _ g hj hi).elim
    · exact Subtype.ext (congrArg (fun k : ↥R => k.1) (hub _ _ g hi hj))

noncomputable def restricted (v : I → G → ℝ) (C U : Finset G) (s : I) (N : I → Finset G)
    (Z : Finset I) (i : I) : Finset I := by
  classical
  exact Z.filter fun j => Covers v C U i (offer s N U j)

@[simp] theorem mem_restricted {i j : I} :
    j ∈ restricted v C U s N Z i ↔ j ∈ Z ∧ Covers v C U i (offer s N U j) := by
  classical
  exact mem_filter

structure Inner (v : I → G → ℝ) (C U : Finset G) (s : I)
    (P Z : Finset I) (N : I → Finset G) : Prop extends Inventory C s P N where
  here : s ∈ Z
  held : P ⊆ Z
  sub : U ⊆ N s
  size : U.card = 3
  paid : ∀ i, i ≠ s → Covers v C U i (N i)
  reject : ∀ i ∈ Z, ∀ D, Covers v C U i D → ∀ j ∉ Z, value v i (N j) < value v i D

omit [DecidableEq I] in
theorem Inner.single (a : Inner v C U s P Z N) :
    ∃ d ∈ N s, d ∉ U ∧ N s = insert d U := by
  have hc : (N s \ U).card = 1 := by rw [card_sdiff_of_subset a.sub, a.quartet.1, a.size]
  obtain ⟨d, hd⟩ := card_eq_one.mp hc
  have hm := mem_sdiff.mp (show d ∈ N s \ U by rw [hd]; exact mem_singleton_self _)
  exact ⟨d, hm.1, hm.2, by rw [← singleton_union, ← hd, sdiff_union_of_subset a.sub]⟩

theorem Inner.slot_fill (a : Inner v C U s P Z N) (hv : ∀ i g, 0 ≤ v i g)
    (h : Seats (restricted v C U s N Z) Y R) :
    Filled v C U Y (R.biUnion (offer s N U)) := by
  obtain ⟨p, hp, he, rfl⟩ := h
  have sub (i : I) : offer s N U i ⊆ N i := by
    by_cases hi : i = s
    · subst i; rw [offer_here]; exact a.sub
    rw [offer_off _ hi]
  refine ⟨fun i => offer s N U (p i), ?_, ?_, ?_⟩
  · intro i
    change Safe v C U i.1 (offer s N U (p i))
    have hc := (mem_restricted.mp (he i)).2
    by_cases hs : p i = s
    · rw [hs, offer_here] at hc ⊢
      exact ⟨hc, fun _ _ h => h.2⟩
    rw [offer_off _ hs] at hc ⊢
    by_cases hm : p i ∈ P
    · exact safe_pair hc (a.pair _ hm).1 (fun _ _ h g hg => h.1 g ((a.pair _ hm).2 hg))
    obtain ⟨x, _, hx⟩ := a.bare _ hs hm
    rw [hx] at hc ⊢
    exact safe_singleton hv hc
  · intro g
    constructor
    · intro hg
      obtain ⟨j, hj, hgj⟩ := mem_biUnion.mp hg
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact ⟨i, hgj⟩
    · rintro ⟨i, hi⟩
      exact mem_biUnion.mpr ⟨p i, mem_image_of_mem _ (mem_attach _ _), hi⟩
  · exact fun i j g hi hj => hp (a.unique _ _ _ (sub _ hi) (sub _ hj))

/-- A failed matching in the restricted market, with all outside labels
still rejected. We use only the markets' actual full bills. -/
theorem Inner.cut (a : Inner v C U s P Z N) (hv : ∀ i g, 0 ≤ v i g)
    (bad : ¬ Seats (restricted v C U s N Z) Z Z) :
    ∃ Y ⊆ Z, s ∈ Y ∧
      (∀ i ∈ Y, ∀ D, (∀ g ∈ C, v i g ≤ value v i D) → Covers v C U i D) ∧
      (∀ i ∈ Y, ∀ j, (∀ g ∈ C, v i g ≤ value v i (offer s N U j)) → j ∈ Y.erase s) ∧
      ∀ e ∈ Z \ Y, Seats (restricted v C U s N Z) (Z \ Y) ((Z \ Y.erase s).erase e) := by
  let M := restricted v C U s N Z
  have sub : Z.biUnion M ⊆ Z :=
    biUnion_subset_iff_forall_subset.mpr (fun _ _ _ h => (mem_restricted.mp h).1)
  have home (i : I) (hi : i ∈ Z.erase s) : i ∈ M i := by
    obtain ⟨his, hiz⟩ := mem_erase.mp hi
    exact mem_restricted.mpr ⟨hiz, by rw [offer_off _ his]; exact a.paid i his⟩
  have start : Seats M (Z.erase s) (Z.erase s) :=
    ⟨Subtype.val, Subtype.val_injective, fun i => home _ i.2, by simp⟩
  obtain ⟨Y, hY, hs, hmiss, hc, _, hrel⟩ := vacancy_cut a.here a.here sub start bad
  have heq : Y.biUnion M = Y.erase s := by
    symm
    refine eq_of_subset_of_card_le ?_ (by have := card_erase_add_one hs; omega)
    intro i hi
    exact mem_biUnion.mpr ⟨i, mem_of_mem_erase hi, home _ (erase_subset_erase _ hY hi)⟩
  have cov (i : I) (hi : i ∈ Y) (D : Finset G)
      (hd : ∀ g ∈ C, v i g ≤ value v i D) : Covers v C U i D := by
    have hnot : ¬ ∀ g ∈ C, v i g ≤ value v i U := by
      intro h
      apply hmiss
      refine mem_biUnion.mpr ⟨i, hi, mem_restricted.mpr ⟨a.here, ?_⟩⟩
      rw [offer_here]
      exact ⟨h, fun g _ => value_mono_of_nonnegative v hv i (erase_subset g _)⟩
    push Not at hnot
    obtain ⟨g, hg, hlt⟩ := hnot
    exact ⟨hd, fun x _ => (value_mono_of_nonnegative v hv i (erase_subset _ _)).trans
      (hlt.le.trans (hd g hg))⟩
  refine ⟨Y, hY, hs, cov, ?_, ?_⟩
  · intro i hi j hj
    have hi' := cov i hi _ hj
    have hjz : j ∈ Z := by
      by_contra hn
      have hlt := a.reject i (hY hi) _ hi' j hn
      have hjs : j ≠ s := fun he => hn (he.symm ▸ a.here)
      rw [offer_off _ hjs] at hlt
      exact lt_irrefl _ hlt
    rw [← heq]
    exact mem_biUnion.mpr ⟨i, hi, mem_restricted.mpr ⟨hjz, hi'⟩⟩
  · intro e he
    rw [heq] at hrel
    exact hrel e (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,
      fun h => (mem_sdiff.mp he).2 (mem_of_mem_erase h)⟩)

#print axioms Inner.cut
end EFXNPlusFive.FreeHole
