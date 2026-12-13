import EFXNPlusFive.InnerComplete

/-!
# Pull terminal pure labels back to the pre-creation placement

At a failed row the unassigned triple can never raise the bill above
the active maximum and the heads of the persistent triple: otherwise
the unassigned triple itself is affordable. Hence every released pure
label has its actual pre-creation holder outside the failed side, as
does any strict predecessor of that holder.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U : Finset G} {P E Z : Finset I}
  {s t r : I} {N W B : I → Finset G} {f : I → G}
  [DecidableEq G] [DecidableEq I] [Fintype I]

noncomputable def lifted (Z E : Finset I) (N B : I → Finset G) : Finset I := by
  classical
  exact (univ \ Z).filter fun i => ∃ j ∈ (univ \ Z) \ E, N i = B j

theorem mem_lifted {i : I} :
    i ∈ lifted Z E N B ↔ i ∉ Z ∧ ∃ j ∈ (univ \ Z) \ E, N i = B j := by
  classical
  simp [lifted]

theorem lifted_sub : lifted Z E N B ⊆ univ \ Z :=
  fun _ hi => mem_sdiff.mpr ⟨mem_univ _, (mem_lifted.mp hi).1⟩

theorem Terminal.upgrade (a : Terminal v C s N U r E B Z)
    (hv : ∀ i g, 0 ≤ v i g) {i : I} (hi : i ∈ Z) {D : Finset G}
    (h : Covers v C U i D) : Dual v C (B s) (B r) i D := by
  have hu : ∀ g ∈ B r, value v i ((B r).erase g) ≤ value v i D := by
    rw [a.persistent]; exact h.2
  refine ⟨h.1, ?_, hu⟩
  intro g hg
  by_contra hn
  have hle := (lt_of_not_ge hn).le.trans
    (value_mono_of_nonnegative v hv i (erase_subset _ _))
  exact a.side.misses hi (notMem_erase s Z) (mem_dualSlots.mpr
    ⟨fun g hg => (h.1 g hg).trans hle,
      fun g _ => value_mono_of_nonnegative v hv i (erase_subset _ _),
      fun g hg => (hu g hg).trans hle⟩)

theorem Terminal.reject (a : Terminal v C s N U r E B Z)
    (hv : ∀ i g, 0 ≤ v i g) {i : I} (hi : i ∈ Z) {D : Finset G}
    (h : Covers v C U i D) {j : I} (hj : j ∉ Z.erase s) :
    value v i (B j) < value v i D := by
  by_contra hn
  have hle := le_of_not_gt hn
  obtain ⟨hf, h₁, h₂⟩ := a.upgrade hv hi h
  exact a.side.misses hi hj (mem_dualSlots.mpr
    ⟨fun g hg => (hf g hg).trans hle, fun g hg => (h₁ g hg).trans hle,
      fun g hg => (h₂ g hg).trans hle⟩)

theorem Terminal.before (a : Terminal v C s N U r E B Z) (hf : Floor v C s N)
    (i : I) (hi : i ≠ s) : Covers v C U i (N i) :=
  ⟨hf i hi, a.oldHeads i hi⟩

theorem Terminal.source_free (a : Terminal v C s N U r E B Z)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N)
    {i : I} (hi : i ∈ lifted Z E N B) {j : I} (hj : edge v s N j i) : j ∉ Z := by
  obtain ⟨_, k, hk, he⟩ := mem_lifted.mp hi
  intro hjz
  have hkn := (mem_sdiff.mp (mem_sdiff.mp hk).1).2
  have hlt := a.reject hv hjz (a.before hf j hj.1) (j := k)
    (fun h => hkn (mem_of_mem_erase h))
  exact hj.2.2.not_ge (by rw [he]; exact hlt.le)

theorem Terminal.lifted_bare (a : Terminal v C s N U r E B Z)
    (n : Inventory C s P N) {i : I} (hi : i ∈ lifted Z E N B) : i ∉ P := by
  obtain ⟨_, j, hj, he⟩ := mem_lifted.mp hi
  obtain ⟨x, hx, h⟩ := a.bare _ (mem_sdiff.mp hj).2
  exact fun hip => hx ((n.pair _ hip).2 (by rw [he, h]; exact mem_singleton_self _))

theorem Terminal.lifted_card (a : Terminal v C s N U r E B Z)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N) :
    (lifted Z E N B).card = ((univ \ Z) \ E).card := by
  let K := (univ \ Z) \ E
  let L := lifted Z E N B
  have heq : L.biUnion N = K.biUnion B := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨_, j, hj, he⟩ := mem_lifted.mp hi
      exact mem_biUnion.mpr ⟨j, hj, he ▸ hxi⟩
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
      obtain ⟨g, hg, hgj⟩ := a.bare j (mem_sdiff.mp hj).2
      rw [hgj, mem_singleton] at hxj
      subst x
      obtain ⟨i, hi⟩ := n.cover g
      have his : i ≠ s := fun h => hg (n.quartet.2 (h ▸ hi))
      have hip : i ∉ P := fun h => hg ((n.pair _ h).2 hi)
      obtain ⟨y, _, hy⟩ := n.bare i his hip
      have hgy : g = y := mem_singleton.mp (hy ▸ hi)
      have he : N i = B j := by rw [hy, hgj, hgy]
      have hiz : i ∉ Z := by
        intro hz
        have hjz := (mem_sdiff.mp (mem_sdiff.mp hj).1).2
        have hlt := a.reject hv hz (a.before hf i his) (j := j)
          (fun h => hjz (mem_of_mem_erase h))
        rw [he] at hlt
        exact lt_irrefl _ hlt
      exact mem_biUnion.mpr ⟨i, mem_lifted.mpr ⟨hiz, j, hj, he⟩, hi⟩
  have hl (i : I) (hi : i ∈ L) : (N i).card = 1 := by
    obtain ⟨_, j, hj, he⟩ := mem_lifted.mp hi
    obtain ⟨_, _, hj'⟩ := a.bare j (mem_sdiff.mp hj).2
    rw [he, hj', card_singleton]
  have hk (j : I) (hj : j ∈ K) : (B j).card = 1 := by
    obtain ⟨_, _, hj'⟩ := a.bare j (mem_sdiff.mp hj).2
    rw [hj', card_singleton]
  have hc := congrArg Finset.card heq
  rw [card_biUnion (n.active.disjoint _), card_biUnion (a.disjoint _),
    sum_eq_card_nsmul hl, sum_eq_card_nsmul hk] at hc
  simpa using hc

theorem Terminal.inner (a : Terminal v C s N U r E B Z)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N)
    (hE : E ⊆ Z) : Inner v C U s P Z N := by
  have hl : lifted Z E N B = univ \ Z := by
    have hdis : Disjoint (univ \ Z) E := disjoint_left.mpr
      (fun _ hi he => (mem_sdiff.mp hi).2 (hE he))
    exact eq_of_subset_of_card_le lifted_sub (by
      rw [a.lifted_card hv hf n, sdiff_eq_self_of_disjoint hdis])
  refine ⟨n, a.side.hole, ?_, a.sub, by rw [← a.persistent]; exact a.second.2,
    a.before hf, ?_⟩
  · intro i hi
    by_contra hn
    exact a.lifted_bare n (by rw [hl]; exact mem_sdiff.mpr ⟨mem_univ _, hn⟩) hi
  · intro i hi D hD j hj
    have hjl : j ∈ lifted Z E N B := by rw [hl]; exact mem_sdiff.mpr ⟨mem_univ _, hj⟩
    obtain ⟨_, k, hk, he⟩ := mem_lifted.mp hjl
    have hkn := (mem_sdiff.mp (mem_sdiff.mp hk).1).2
    rw [he]
    exact a.reject hv hi hD (fun h => hkn (mem_of_mem_erase h))

variable [Fintype G]

theorem Terminal.escape (a : Terminal v C s N U r E B Z)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) (n : Inventory C s P N)
    (clear : Quartet.Clear (edge v s N))
    (hmark : ∀ i, f i ∈ C) (htop : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (rank : ∀ Y ⊆ Z, s ∈ Y → ShutInner v C U s N Y →
      Y.card ≤ (Y.biUnion (eligible v C)).card + 2 ∧ MatchOn (withTop (eligible v C) f) Y)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) : ∃ e ∈ E, e ∉ Z := by
  by_contra hn
  have he : E ⊆ Z := fun i hi => by_contra (fun h => hn ⟨i, hi, h⟩)
  have inner := a.inner hv hf n he
  have hk : (univ \ Z).Nonempty := by
    obtain ⟨i, hi, hin⟩ := (ssubset_iff_of_subset (subset_univ Z)).mp
      (ssubset_of_subset_of_ne (subset_univ Z) a.side.proper)
    exact ⟨i, mem_sdiff.mpr ⟨hi, hin⟩⟩
  obtain ⟨t, ht, src⟩ := clear _ hk
  have htz := (mem_sdiff.mp ht).2
  have hts : t ≠ s := fun h => htz (h.symm ▸ a.side.hole)
  apply no
  apply inner.complete hv hmark htop rank htz
  intro i hi
  by_cases hiz : i ∈ Z
  · exact (inner.reject i hiz _ (inner.paid i hi) t htz).le
  exact le_of_not_gt (fun h => src i (mem_sdiff.mpr ⟨mem_univ _, hiz⟩) ⟨hi, hts, h⟩)

theorem Start.escape (n : Start v C f W s P N)
    (a : Terminal v C s N U r E B Z) (hv : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) : ∃ e ∈ E, e ∉ Z := by
  apply a.escape hv n.floor n.choice.toInventory n.clear n.rank.mark n.rank.top _ no
  intro Y hy _ _
  have hpr : Y ≠ univ := fun h => a.side.proper
    (Subset.antisymm (subset_univ _) (h ▸ hy))
  exact ⟨n.rank.proper _ hpr, n.rank.augment _ hpr⟩

#print axioms Terminal.escape
#print axioms Start.escape
end EFXNPlusFive.FreeHole
