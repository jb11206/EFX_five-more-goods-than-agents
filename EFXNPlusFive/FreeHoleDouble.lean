import EFXNPlusFive.FreeHoleCut

/-!
# The common-bill double-triple test

One triple is omitted. If it can replace the other on the same
occupied rows at the common bill, a failed full assignment forces the
two-hole blocked witness for the original prices. Equivalently it suffices
that the second triple be outside the failed side.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoFlexibleReduction

variable {I G : Type*} {v : I → G → ℝ} {C : Finset G} {s r : I}
  {A W : I → Finset G} {E Z : Finset I} {f : I → G}

structure Double (C : Finset G) (s r : I) (E : Finset I) (A : I → Finset G) :
    Prop extends Active C E A where
  distinct : s ≠ r
  first : s ∈ E ∧ (A s).card = 3
  second : r ∈ E ∧ (A r).card = 3
  pair : ∀ j ∈ E, j ≠ s → j ≠ r → (A j).card = 2

variable [DecidableEq G]

/-- Active floor plus both sets of two-atom heads. -/
def Dual (v : I → G → ℝ) (C T U : Finset G) (i : I) (D : Finset G) : Prop :=
  (∀ x ∈ C, v i x ≤ value v i D) ∧
  (∀ g ∈ T, value v i (T.erase g) ≤ value v i D) ∧
  (∀ g ∈ U, value v i (U.erase g) ≤ value v i D)

theorem Double.guard (a : Double C s r E A) (hv : ∀ i g, 0 ≤ v i g)
    {i : I} {D : Finset G} (h : Dual v C (A s) (A r) i D)
    (k : I) (g : G) (hg : g ∈ A k) :
    value v i ((A k).erase g) ≤ value v i D := by
  by_cases hks : k = s
  · subst k; exact h.2.1 g hg
  by_cases hkr : k = r
  · subst k; exact h.2.2 g hg
  by_cases hke : k ∈ E
  · have h1 : ((A k).erase g).card = 1 := by
      rw [card_erase_of_mem hg, a.pair k hke hks hkr]
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    have hm : x ∈ A k := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _)
    simpa [value, hx] using h.1 _ (a.inside k hke hm)
  obtain ⟨q, _, he⟩ := a.bare k hke
  rw [he, mem_singleton] at hg
  rw [he, hg, erase_singleton]
  simpa [value] using value_nonnegative v hv i D

variable [Fintype I]

noncomputable def dualSlots (v : I → G → ℝ) (C : Finset G) (s r : I)
    (A : I → Finset G) (i : I) : Finset I := by
  classical
  exact univ.filter fun j => Dual v C (A s) (A r) i (A j)

@[simp] theorem mem_dualSlots {i j : I} :
    j ∈ dualSlots v C s r A i ↔ Dual v C (A s) (A r) i (A j) := by
  classical
  simp [dualSlots]

variable [DecidableEq I]

/-- If neither triple is admissible on a row then both lie below the
active maximum: the dearer whole triple would pay every head of either. -/
theorem double_cheap (hv : ∀ i g, 0 ≤ v i g)
    (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (side : Side (dualSlots v C s r A) s Z) (hr : r ∉ Z.erase s)
    {i : I} (hi : i ∈ Z) :
    value v i (A s) < v i (f i) ∧ value v i (A r) < v i (f i) := by
  have hs' := side.misses hi (notMem_erase s Z)
  have hr' := side.misses hi hr
  rcases le_total (value v i (A s)) (value v i (A r)) with h | h
  · have hlt : value v i (A r) < v i (f i) := by
      by_contra hn
      exact hr' (mem_dualSlots.mpr ⟨fun g hg => (ht i g hg).trans (le_of_not_gt hn),
        fun g _ => (value_mono_of_nonnegative v hv i (erase_subset g _)).trans h,
        fun g _ => value_mono_of_nonnegative v hv i (erase_subset g _)⟩)
    exact ⟨h.trans_lt hlt, hlt⟩
  · have hlt : value v i (A s) < v i (f i) := by
      by_contra hn
      exact hs' (mem_dualSlots.mpr ⟨fun g hg => (ht i g hg).trans (le_of_not_gt hn),
        fun g _ => value_mono_of_nonnegative v hv i (erase_subset g _),
        fun g _ => (value_mono_of_nonnegative v hv i (erase_subset g _)).trans h⟩)
    exact ⟨hlt, h.trans_lt hlt⟩

variable [Fintype G]

theorem Double.blocked (a : Double C s r E A) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (paid : ∀ i, i ≠ s → Dual v C (A s) (A r) i (A i))
    (side : Side (dualSlots v C s r A) s Z) (hr : r ∉ Z.erase s)
    (wa : ∃ i, value v i (W i) < value v i (A s))
    (wb : ∃ i, value v i (W i) < value v i (A r)) :
    Blocked v C f W Z (A s) (A r) := by
  have low : ∀ i ∈ Z, value v i (A s) < v i (f i) ∧ value v i (A r) < v i (f i) :=
    fun _ hi => double_cheap hv ht side hr hi
  have hclosed (i : I) (hi : i ∈ Z) (j : I)
      (h : ∀ g ∈ C, v i g ≤ value v i (A j)) : j ∈ Z.erase s := by
    rw [← side.exact]
    obtain ⟨hs, hr⟩ := low i hi
    exact mem_biUnion.mpr ⟨i, hi, mem_dualSlots.mpr ⟨h,
      fun g _ => (value_mono_of_nonnegative v hv i (erase_subset g _)).trans
        (hs.le.trans (h _ (hf i))),
      fun g _ => (value_mono_of_nonnegative v hv i (erase_subset g _)).trans
        (hr.le.trans (h _ (hf i)))⟩⟩
  have hp (i : I) (hi : i ≠ s) := (paid i hi).1
  have hcap : Z.card ≤ (Z.biUnion (eligible v C)).card + 2 := by
    have hss : Z ∩ E ⊂ E := by
      refine ⟨inter_subset_right, ?_⟩
      intro he
      exact hr (mem_erase.mpr ⟨Ne.symm a.distinct, (mem_inter.mp (he a.second.1)).1⟩)
    have hlt := card_lt_card hss
    rw [a.three] at hlt
    have he := card_sdiff_add_card_inter Z E
    rw [(a.internal a.first.1 hp hclosed).2] at he
    omega
  have hgap := (a.split hv hf ht a.first.1 side.hole hp hclosed hcap).1
  exact ⟨side.proper, hgap, ⟨a.first.2, a.inside _ a.first.1⟩,
    ⟨a.second.2, a.inside _ a.second.1⟩,
    disjoint_left.mpr (fun {_} hs hr => a.distinct (a.unique _ _ _ hs hr)), low, wa, wb⟩

theorem Double.blocked_of_second (a : Double C s r E A) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (paid : ∀ i, i ≠ s → Dual v C (A s) (A r) i (A i))
    (alt : Seats (dualSlots v C s r A) (univ.erase s) (univ.erase r))
    (wa : ∃ i, value v i (W i) < value v i (A s))
    (wb : ∃ i, value v i (W i) < value v i (A r)) :
    ∃ Z, Blocked v C f W Z (A s) (A r) := by
  have hfail : ¬ Seats (dualSlots v C s r A) univ univ :=
    a.fails no (fun _ _ hm => a.guard hv (mem_dualSlots.mp hm))
  have hm : s ∈ (univ.erase s).biUnion (dualSlots v C s r A) :=
    alt.packets_subset (mem_erase.mpr ⟨a.distinct, mem_univ _⟩)
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hm
  obtain ⟨Z, side⟩ := side_of_failure
    (fun i hi => mem_dualSlots.mpr (paid i hi)) ⟨i, hi⟩ hfail
  exact ⟨Z, a.blocked hv hf ht paid side (side.second alt) wa wb⟩

#print axioms Double.blocked
#print axioms Double.blocked_of_second
end EFXNPlusFive.FreeHole
