import EFXNPlusFive.PaidInventory
import EFXNPlusFive.Exterior

/-!
# The pure deficiency-four exclusion

We do not invoke a global selector. In an isolated exterior of bare holders
we first permute the exterior receipts, improving weakly, and then append
the actual spare to a source. The resulting allocation is a complete
labelled owner map, not just a placement at the old floors.
-/

namespace EFXNPlusFive

open Finset

variable {I G : Type*}

/-- A bare source absorbs the only unused label. All comparisons are made
for the actual two possible deletions from the enlarged packet. -/
theorem complete_bare_source [Fintype G] [DecidableEq G]
    {v : I → G → ℝ} {B : I → Finset G} (hv : ∀ i g, 0 ≤ v i g)
    (hefx : LiteralEFX v B)
    (huniq : ∀ i j g, g ∈ B i → g ∈ B j → i = j)
    {x : G} (hfree : ∀ i, x ∉ B i)
    (hcover : ∀ g, g ≠ x → ∃ i, g ∈ B i)
    (hprice : ∀ i, v i x ≤ value v i (B i))
    {s : I} {q : G} (hbare : B s = {q})
    (hsrc : ∀ i, value v i (B s) ≤ value v i (B i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  classical
  let A (i : I) := if i = s then insert x (B i) else B i
  have has : A s = insert x (B s) := ite_eq_left rfl
  have hao (i : I) (hi : i ≠ s) : A i = B i := ite_eq_right hi
  have hsubset (i : I) : B i ⊆ A i := by
    by_cases hi : i = s
    · subst i
      rw [has]
      exact subset_insert _ _
    · rw [hao i hi]
  have hgain (i : I) : value v i (B i) ≤ value v i (A i) :=
    sum_le_sum_of_subset_of_nonneg (hsubset i) (fun g _ _ => hv i g)
  have hx (i : I) (hi : x ∈ A i) : i = s := by
    by_contra hn
    exact hfree i (hao i hn ▸ hi)
  have hg (i : I) (g : G) (hne : g ≠ x) (hi : g ∈ A i) : g ∈ B i := by
    by_cases his : i = s
    · subst i
      rw [has, mem_insert] at hi
      exact hi.resolve_left hne
    · rwa [hao i his] at hi
  refine exists_efx_of_bundles v A ?_ ?_ ?_
  · intro g
    by_cases he : g = x
    · subst g
      exact ⟨s, by rw [has]; exact mem_insert_self _ _⟩
    obtain ⟨i, hi⟩ := hcover g he
    exact ⟨i, hsubset i hi⟩
  · intro i j g hi hj
    by_cases he : g = x
    · subst g
      exact (hx i hi).trans (hx j hj).symm
    exact huniq i j g (hg i g he hi) (hg j g he hj)
  · intro i j g hmem
    apply le_trans _ (hgain i)
    by_cases hj : j = s
    · subst j
      rw [has] at hmem ⊢
      rcases mem_insert.mp hmem with rfl | hgs
      · rw [erase_insert (hfree s)]
        exact hsrc i
      · have hxg : x ≠ g := fun h => hfree s (h.symm ▸ hgs)
        rw [erase_insert_of_ne hxg, hbare]
        rw [hbare, mem_singleton] at hgs
        rw [hgs, erase_singleton]
        simpa [value] using hprice i
    · rw [hao j hj] at hmem ⊢
      exact hefx i j g hmem

namespace PaidFour

variable {v : I → G → ℝ} {C : Finset G} {P : Finset I} {B : I → Finset G}
  (h : PaidFour v C P B)

include h

/-- Moving existing labelled packets along any improving permutation that
preserves the pair rows preserves the paid inventory. -/
theorem reseat (σ : Equiv.Perm I) (hp : ∀ i, σ i ∈ P ↔ i ∈ P)
    (hu : ∀ i, value v i (B i) ≤ value v i (B (σ i))) :
    PaidFour v C P (fun i => B (σ i)) := by
  refine ⟨h.four, fun i hi => h.pair (σ i) ((hp i).2 hi),
    fun i hi => h.bare (σ i) (fun hk => hi ((hp i).1 hk)), ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, hi⟩ := h.outside g hg
    exact ⟨σ.symm i, by simpa using hi⟩
  · exact fun i j g hi hj => σ.injective (h.unique _ _ g hi hj)
  · exact fun i g hg => (h.paid i g hg).trans (hu i)

variable [Fintype I] [Fintype G] [DecidableEq G]

theorem append_bare (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5) {s : I} (hs : s ∉ P)
    (hsrc : ∀ i, value v i (B s) ≤ value v i (B i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  obtain ⟨q, _, hb⟩ := h.bare s hs
  obtain ⟨x, ⟨hx, hfree⟩, hu⟩ := h.exists_spare hex
  refine complete_bare_source hv (h.literalEFX hv) h.unique hfree ?_
    (fun i => h.paid i x hx) hb hsrc
  intro g hg
  by_contra hn
  have hf (i : I) : g ∉ B i := fun hh => hn ⟨i, hh⟩
  exact hg (hu _ ⟨(mem_sdiff.mp ((h.spare_iff g).2 hf)).1, hf⟩)

/-- The exterior may be empty of *current* sources. Permute it first.
The source supplied by the selector is an original packet index s;
its new holder is σ⁻¹(s), not necessarily s. -/
theorem exterior_exit (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5) (O : Finset I) (hne : O.Nonempty)
    (hbare : ∀ i ∈ O, i ∉ P)
    (hguard : ∀ i ∉ O, ∀ j ∈ O, value v i (B j) ≤ value v i (B i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  obtain ⟨σ, hfix, hgain, s, hs, hsrc⟩ :=
    Exterior.exists_source_perm O hne (fun i j => value v i (B j))
  have hfixP (i : I) (hi : i ∈ P) : σ i = i := hfix i (fun hu => hbare i hu hi)
  have hp (i : I) : σ i ∈ P ↔ i ∈ P := by
    constructor
    · intro hσ
      have he : σ i = i := σ.injective (hfixP _ hσ)
      rwa [he] at hσ
    · intro hi
      rwa [hfixP _ hi]
  have hnew := h.reseat σ hp hgain
  apply hnew.append_bare hv hex (s := σ.symm s)
  · intro hmem
    exact hbare s hs (by simpa using (hp _).2 hmem)
  · intro i
    rw [σ.apply_symm_apply]
    by_cases hi : i ∈ O
    · exact hsrc i hi
    · exact (hguard i hi s hs).trans (hgain i)

/-- A proper block cannot have pure deficiency four under nonexistence.
This needs no genericity and no strict-price assumptions. -/
theorem proper_defect_three (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) {D : Finset I} (hd : D ≠ univ) :
    D.card ≤ (D.biUnion (eligible v C)).card + 3 := by
  classical
  by_contra hh
  have h4 := h.defect_four D
  have he : D.card = (D.biUnion (eligible v C)).card + 4 := by omega
  obtain ⟨hp, hu⟩ := h.saturated he
  have hne : Dᶜ.Nonempty := by
    obtain ⟨i, _, hi⟩ := (ssubset_iff_of_subset (subset_univ D)).mp
      (ssubset_of_subset_of_ne (subset_univ D) hd)
    exact ⟨i, mem_compl.mpr hi⟩
  have hbare (j : I) (hj : j ∈ Dᶜ) : j ∉ P := fun h => mem_compl.mp hj (hp h)
  apply no
  apply h.exterior_exit hv hex Dᶜ hne hbare
  intro i hi j hj
  have hiD : i ∈ D := by simpa using hi
  obtain ⟨q, hq, hb⟩ := h.bare j (hbare j hj)
  by_contra hgt
  have hl : value v i (B i) ≤ v i q := by
    simpa only [hb, value, sum_singleton] using (lt_of_not_ge hgt).le
  have hm : q ∈ D.biUnion (eligible v C) :=
    mem_biUnion.mpr ⟨i, hiD, mem_eligible.mpr ⟨hq, fun g hg => (h.paid i g hg).trans hl⟩⟩
  rw [← hu] at hm
  obtain ⟨k, hk, hqk⟩ := mem_biUnion.mp hm
  have heq : j = k := h.unique j k q (by rw [hb]; exact mem_singleton_self _) hqk
  exact mem_compl.mp hj (heq.symm ▸ (mem_sdiff.mp hk).1)

end PaidFour

#print axioms complete_bare_source
#print axioms PaidFour.append_bare
#print axioms PaidFour.exterior_exit
#print axioms PaidFour.proper_defect_three
end EFXNPlusFive
