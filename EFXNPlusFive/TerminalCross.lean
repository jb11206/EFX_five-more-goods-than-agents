import EFXNPlusFive.TerminalLift

/-!
# Exact exterior of a crossed terminal

The released active pair is unique. Every interior row has a genuine
two-good head of the persistent triple above the active maximum, so U
can be given to the old vacancy. This yields an actual 322 placement
with one spare, and rules out a source among the lifted pure seats.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U : Finset G} {P E Z : Finset I}
  {s t r e : I} {N W B : I → Finset G} {f : I → G} {d : G}
  [dg : DecidableEq G] [DecidableEq I] [Fintype I]

structure Cross (v : I → G → ℝ) (C : Finset G) (s : I) (N : I → Finset G)
    (U : Finset G) (r : I) (E : Finset I) (B : I → Finset G) (Z : Finset I) (e : I) :
    Prop extends Terminal v C s N U r E B Z where
  active_pair : e ∈ E
  out : e ∉ Z

theorem Cross.es (a : Cross v C s N U r E B Z e) : e ≠ s :=
  fun h => a.out (h.symm ▸ a.side.hole)

theorem Cross.er (a : Cross v C s N U r E B Z e) : e ≠ r :=
  fun h => a.out (h.symm ▸ mem_of_mem_erase a.fixed)

theorem Cross.pair_size (a : Cross v C s N U r E B Z e) : (B e).card = 2 :=
  a.pair e a.active_pair a.es a.er

theorem Cross.trio (a : Cross v C s N U r E B Z e) : E = {e,s,r} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset a.active_pair
      (insert_subset a.first.1 (singleton_subset_iff.mpr a.second.1))
  · have hen : e ∉ ({s,r} : Finset I) := by simp [a.es, a.er]
    rw [card_insert_of_notMem hen, card_pair a.distinct, a.three]

theorem Cross.third (a : Cross v C s N U r E B Z e)
    {j : I} (hj : j ∈ E) (hjs : j ≠ s) (hjr : j ≠ r) : j = e := by
  rw [a.trio] at hj
  simpa [hjs, hjr] using hj

theorem Cross.high (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    {i : I} (hi : i ∈ Z) : ∃ g ∈ U, v i (f i) < value v i (U.erase g) := by
  by_contra hn
  have hf' : Covers v C U i {f i} := by
    refine ⟨fun g hg => by simpa [value] using ht i g hg, ?_⟩
    intro g hg
    simpa [value] using le_of_not_gt (fun h => hn ⟨g, hg, h⟩)
  obtain ⟨j, hj⟩ := a.cover (f i)
  have hje := (a.index hj).1 (hf i)
  have hjz : j ∈ Z.erase s := by
    by_contra h
    exact (a.reject hv hi hf' h).not_ge
      (value_mono_of_nonnegative v hv i (singleton_subset_iff.mpr hj))
  have hjr : j = r := by
    by_contra h
    exact a.out ((a.third hje (mem_erase.mp hjz).1 h) ▸ mem_of_mem_erase hjz)
  subst j
  rw [a.persistent] at hj
  have h3 : U.card = 3 := by rw [← a.persistent]; exact a.second.2
  obtain ⟨g, hg, hne⟩ := exists_mem_ne (show 1 < U.card by omega) (f i)
  have sub : {f i} ⊆ U.erase g :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨Ne.symm hne, hj⟩)
  have hnq : ({f i} : Finset G) ≠ U.erase g := by
    intro h
    have hc := congrArg Finset.card h
    rw [card_singleton, card_erase_of_mem hg, h3] at hc
    omega
  exact (generic i).ne hnq (le_antisymm (value_mono_of_nonnegative v hv i sub) (hf'.2 g hg))

theorem Cross.whole (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    {i : I} (hi : i ∈ Z) : Covers v C U i U := by
  obtain ⟨g, hg, hgt⟩ := a.high hv generic hf ht hi
  exact ⟨fun y hy => (ht i y hy).trans (hgt.le.trans
    (value_mono_of_nonnegative v hv i (erase_subset _ _))),
    fun _ _ => value_mono_of_nonnegative v hv i (erase_subset _ _)⟩

theorem Cross.spare (a : Cross v C s N U r E B Z e)
    (n : Inventory C s P N) : ∃ d ∈ C, d ∉ U ∧ N s = insert d U := by
  have hc : (N s \ U).card = 1 := by
    rw [card_sdiff_of_subset a.sub, n.quartet.1, ← a.persistent, a.second.2]
  obtain ⟨x, hx⟩ := card_eq_one.mp hc
  have hm := mem_sdiff.mp (show x ∈ N s \ U by rw [hx]; exact mem_singleton_self _)
  exact ⟨x, n.quartet.2 hm.1, hm.2, by rw [← singleton_union, ← hx, sdiff_union_of_subset a.sub]⟩

theorem Cross.placement (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N)
    (hu : Covers v C U s U) (hd : N s = insert d U) (hdu : d ∉ U) :
    PaidThree v C (insert s P) (offer s N U) ∧
      (∀ i, d ∉ offer s N U i) ∧ (∀ g, g ≠ d → ∃ i, g ∈ offer s N U i) := by
  have h3 : U.card = 3 := by rw [← a.persistent]; exact a.second.2
  have h := n.trial a.sub (Or.inr h3)
  have pay (i : I) : Covers v C U i (offer s N U i) := by
    by_cases hi : i = s
    · subst i; rwa [offer_here]
    rw [offer_off _ hi]
    exact a.before hf i hi
  refine ⟨⟨n.active.three, ?_, h.outside, h.keeps,
    fun _ _ _ h₁ h₂ => n.unique _ _ _ (h.subset _ h₁) (h.subset _ h₂),
    fun i => (pay i).1, ?_⟩, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, (h.subset i).trans (n.active.inside _ hi)⟩
    rcases h.small _ hi with h | ⟨h, _⟩ <;> omega
  · intro dd
    have he := Subsingleton.elim dd dg
    subst dd
    intro i j g hg
    by_cases hjs : j = s
    · subst j
      rw [offer_here] at hg ⊢
      exact (pay i).2 _ hg
    rw [offer_off _ hjs] at hg ⊢
    by_cases hj : j ∈ P
    · have h1 : ((N j).erase g).card = 1 := by rw [card_erase_of_mem hg, (n.pair _ hj).1]
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have hm : x ∈ N j := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _)
      simpa [value, hx] using (pay i).1 x ((n.pair j hj).2 hm)
    obtain ⟨x, _, hx⟩ := n.bare j hjs hj
    rw [hx, mem_singleton] at hg
    rw [hx, hg, erase_singleton]
    simpa [value] using value_nonnegative v hv i (offer s N U i)
  · intro i hi
    have his := n.unique i s d (h.subset i hi) (by rw [hd]; exact mem_insert_self _ _)
    subst i
    rw [offer_here] at hi
    exact hdu hi
  · intro g hgd
    obtain ⟨i, hi⟩ := n.cover g
    by_cases his : i = s
    · subst i; rw [hd] at hi
      exact ⟨s, by rw [offer_here]; exact (mem_insert.mp hi).resolve_left hgd⟩
    exact ⟨i, by rwa [offer_off _ his]⟩

variable [Fintype G]

theorem Cross.pure_incoming (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N)
    (hu : Covers v C U s U)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (hi : t ∈ lifted Z E N B) :
    ∃ j ∉ Z, edge v s N j t := by
  by_contra hn
  obtain ⟨htz, j, hj, he⟩ := mem_lifted.mp hi
  have hts : t ≠ s := fun h => htz (h.symm ▸ a.side.hole)
  obtain ⟨d, hdc, hdu, hd⟩ := a.spare n
  obtain ⟨m, hfree, hc⟩ := a.placement hv hf n hu hd hdu
  have htp : t ∉ insert s P := fun h => (mem_insert.mp h).elim hts (a.lifted_bare n hi)
  apply no
  apply m.bare_exit_of_one_spare hv hdc hfree hc htp
  intro i
  rw [offer_off _ hts]
  by_cases his : i = s
  · subst i
    rw [offer_here, he]
    have hjn := (mem_sdiff.mp (mem_sdiff.mp hj).1).2
    exact (a.reject hv a.side.hole hu (fun h => hjn (mem_of_mem_erase h))).le
  rw [offer_off _ his]
  apply le_of_not_gt
  intro hlt
  have h : edge v s N i t := ⟨his, hts, hlt⟩
  exact hn ⟨i, a.source_free hv hf hi h, h⟩

theorem Start.cross (n : Start v C f W s P N) (w : PaidThree v C E W)
    (hv : ∀ i g, 0 ≤ v i g) (generic : ∀ i, Function.Injective (value v i))
    (h8 : C.card = 8) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ U r E' B Z e, Cross v C s N U r E' B Z e := by
  obtain ⟨U, r, E', B, Z, a⟩ := n.terminal w hv generic h8 no no4
  obtain ⟨e, he, hen⟩ := n.escape a hv no
  exact ⟨U, r, E', B, Z, e, a, he, hen⟩

#print axioms Cross.high
#print axioms Cross.pure_incoming
#print axioms Start.cross
end EFXNPlusFive.FreeHole
