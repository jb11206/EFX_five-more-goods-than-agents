import EFXNPlusFive.FreeHoleDouble

/-!
# Same-vacancy exchanges at a higher common bill

The old receipts only need a floor and the heads of one triple.
An old packet that cannot pay the new bill can be replaced by the
fresh packet at its claimant. Hall makes the needed final suffix
simultaneous without enumerating paths.
-/
namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {N : I → Finset I} {v : I → G → ℝ} {C : Finset G}
    {s r : I} {A X : I → Finset G} {d : I → I}

variable [Fintype I] [DecidableEq I]

/-- One fresh slot s. The occupied rows are all rows except s, and the
alternate placement drops r, which is different from s. -/
theorem switch_seats (hsr : s ≠ r) (cur : ∀ i, i ≠ s → i ∈ N i)
    (alt : ∀ i, i ≠ s → d i ≠ r)
    (inj : Set.InjOn d (↑(univ.erase s) : Set I))
    (test : ∀ i, i ≠ s → d i ∈ N i ∨ s ∈ N i) :
    Seats N (univ.erase s) (univ.erase r) := by
  apply seats_of_restricted_hall
  · rw [card_erase_of_mem (mem_univ _),card_erase_of_mem (mem_univ _)]
  intro Y hY
  have his (i) (hi : i ∈ Y) := (mem_erase.mp (hY hi)).1
  by_cases hr : r ∈ Y
  · by_cases hs : s ∈ Y.biUnion N
    · have hsub : insert s (Y.erase r) ⊆ Y.biUnion N ∩ univ.erase r := by
        apply insert_subset (mem_inter.mpr ⟨hs,mem_erase.mpr ⟨hsr,mem_univ _⟩⟩)
        intro i hi
        obtain ⟨hir,hiy⟩ := mem_erase.mp hi
        exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hiy,cur _ (his _ hiy)⟩,
          mem_erase.mpr ⟨hir,mem_univ _⟩⟩
      have hns : s ∉ Y.erase r := fun h => his _ (mem_of_mem_erase h) rfl
      apply le_trans _ (card_le_card hsub)
      rw [card_insert_of_notMem hns,card_erase_add_one hr]
    apply card_le_card_of_injOn d
    · intro i hi
      have ho := (test _ (his _ hi)).resolve_right (fun h => hs (mem_biUnion.mpr ⟨i,hi,h⟩))
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,ho⟩,
        mem_erase.mpr ⟨alt i (his _ hi),mem_univ _⟩⟩
    exact fun _ hi _ hj => inj (hY hi) (hY hj)
  apply card_le_card
  intro i hi
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,cur i (his i hi)⟩,
    mem_erase.mpr ⟨fun e => hr (e ▸ hi),mem_univ _⟩⟩

variable [DecidableEq G]

/-- The old assignment of all packets save one, at the old bill.
It can use a proper subpacket of the new slot s. -/
def Switch (v : I → G → ℝ) (C : Finset G) (s r : I) (A : I → Finset G) : Prop :=
  ∃ d : I → I, Set.InjOn d (↑(univ.erase s) : Set I) ∧
    ∀ i, i ≠ s → d i ≠ r ∧ Covers v C (A r) i (A (d i))

theorem Switch.of_indices (hv : ∀ i g, 0 ≤ v i g)
    (inj : Set.InjOn d (↑(univ.erase s) : Set I))
    (dest : ∀ i, i ≠ s → d i ≠ r ∧ X i ⊆ A (d i))
    (bill : ∀ i, i ≠ s → Covers v C (A r) i (X i)) :
    Switch v C s r A := by
  refine ⟨d,inj,?_⟩
  intro i hi
  have he := value_mono_of_nonnegative v hv i (dest i hi).2
  exact ⟨(dest i hi).1,fun _ h => ((bill i hi).1 _ h).trans he,
    fun _ h => ((bill i hi).2 _ h).trans he⟩

/-- A physical test avoiding an injection argument at each call.
Two disjoint old C packets need at least four goods if hosted together.
A pure singleton can only be hosted by its own pure slot. -/
theorem Switch.of_packets (hv : ∀ i g, 0 ≤ v i g)
    (old : ∀ i, i ≠ s → (2 ≤ (X i).card ∧ X i ⊆ C) ∨ ∃ g ∉ C, X i = {g})
    (apart : ∀ i, i ≠ s → ∀ j, j ≠ s → i ≠ j → Disjoint (X i) (X j))
    (dest : ∀ i, i ≠ s → ∃ j, j ≠ r ∧ X i ⊆ A j)
    (slots : ∀ j, j ≠ r → ((A j).card ≤ 3 ∧ A j ⊆ C) ∨ ∃ g ∉ C, A j = {g})
    (bill : ∀ i, i ≠ s → Covers v C (A r) i (X i)) :
    Switch v C s r A := by
  let d (i) := if hi : i ≠ s then (dest i hi).choose else s
  have hd (i) (hi : i ≠ s) : d i ≠ r ∧ X i ⊆ A (d i) := by
    rw [show d i = (dest i hi).choose from dite_eq_left hi]
    exact (dest i hi).choose_spec
  apply Switch.of_indices hv _ hd bill
  intro i hi j hj eq
  have his := (mem_erase.mp hi).1
  have hjs := (mem_erase.mp hj).1
  by_contra ne
  have hsub := union_subset (hd i his).2 (show X j ⊆ A (d i) by rw [eq]; exact (hd j hjs).2)
  have hc := card_le_card hsub
  rw [card_union_of_disjoint (apart i his j hjs ne)] at hc
  rcases slots (d i) (hd i his).1 with ⟨h3,hC⟩ | ⟨g,_,he⟩
  · have both : ∀ l, l ≠ s → X l ⊆ A (d i) → 2 ≤ (X l).card := by
      intro l hl hs
      rcases old l hl with ho | ⟨g,hg,he⟩
      · exact ho.1
      exact (hg (hC (hs (by rw [he]; exact mem_singleton_self _)))).elim
    have := both i his (hd i his).2
    have := both j hjs (by rw [eq]; exact (hd j hjs).2)
    omega
  · have pos (l) (hl : l ≠ s) : 0 < (X l).card := by
      rcases old l hl with ⟨h,_⟩ | ⟨_,_,e⟩
      · omega
      rw [e,card_singleton]; decide
    have := pos i his
    have := pos j hjs
    rw [he,card_singleton] at hc
    omega

/-- The same Hall exchange works for either a new triple head bill
or an omitted singleton's price. -/
theorem Switch.seats (a : Switch v C s r A) (hsr : s ≠ r)
    (cur : ∀ i, i ≠ s → i ∈ N i)
    (test : ∀ i, i ≠ s → ∀ j, Covers v C (A r) i (A j) → j ∈ N i ∨ s ∈ N i) :
    Seats N (univ.erase s) (univ.erase r) := by
  obtain ⟨d,inj,dest⟩ := a
  exact switch_seats hsr cur (fun _ hi => (dest _ hi).1) inj
    (fun _ hi => test _ hi _ (dest _ hi).2)

variable {E : Finset I} {f : I → G} {W : I → Finset G}

theorem Double.switch (a : Double C s r E A) (hv : ∀ i g, 0 ≤ v i g)
    (old : ∀ i, i ≠ s → (2 ≤ (X i).card ∧ X i ⊆ C) ∨ ∃ g ∉ C, X i = {g})
    (apart : ∀ i, i ≠ s → ∀ j, j ≠ s → i ≠ j → Disjoint (X i) (X j))
    (dest : ∀ i, i ≠ s → ∃ j, j ≠ r ∧ X i ⊆ A j)
    (bill : ∀ i, i ≠ s → Covers v C (A r) i (X i)) :
    Switch v C s r A := by
  apply Switch.of_packets hv old apart dest _ bill
  intro j hj
  by_cases he : j ∈ E
  · refine Or.inl ⟨?_,a.inside _ he⟩
    by_cases h : j = s
    · rw [h,a.first.2]
    rw [a.pair _ he h hj]; decide
  exact Or.inr (a.bare j he)

theorem Double.second_seats (a : Double C s r E A) (hv : ∀ i g, 0 ≤ v i g)
    (paid : ∀ i, i ≠ s → Dual v C (A s) (A r) i (A i)) (old : Switch v C s r A) :
    Seats (dualSlots v C s r A) (univ.erase s) (univ.erase r) := by
  apply old.seats a.distinct (fun i hi => mem_dualSlots.mpr (paid i hi))
  intro i _ j h
  by_cases hp : ∀ g ∈ A s, value v i ((A s).erase g) ≤ value v i (A j)
  · exact Or.inl (mem_dualSlots.mpr ⟨h.1,hp,h.2⟩)
  push Not at hp
  obtain ⟨g,hg,hgt⟩ := hp
  have hle := hgt.le.trans (value_mono_of_nonnegative v hv i (erase_subset _ _))
  exact Or.inr (mem_dualSlots.mpr ⟨fun _ hx => (h.1 _ hx).trans hle,
    fun _ _ => value_mono_of_nonnegative v hv i (erase_subset _ _),fun _ hx => (h.2 _ hx).trans hle⟩)

theorem Double.blocked_of_switch [Fintype G] (a : Double C s r E A) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (paid : ∀ i, i ≠ s → Dual v C (A s) (A r) i (A i)) (old : Switch v C s r A)
    (wa : ∃ i, value v i (W i) < value v i (A s))
    (wb : ∃ i, value v i (W i) < value v i (A r)) :
    ∃ Z, TwoFlexibleReduction.Blocked v C f W Z (A s) (A r) :=
  a.blocked_of_second hv hf ht no paid (a.second_seats hv paid old) wa wb

#print axioms Switch.of_packets
#print axioms Double.blocked_of_switch
end EFXNPlusFive.FreeHole
