import EFXNPlusFive.FreeSwitch
import EFXNPlusFive.MobileRepack

/-!
# A singleton omitted by an optional triple, at any vacancy

The pre-sale placement pays the triple's heads but need not pay the
new omitted singleton. The exact old placement is enough to force the
whole triple below the active floor on every failed side. Thus a single
support buyer separates that side from the one-sided obstruction.
-/
namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu PaidFour

variable {I G : Type*} [Fintype I] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C : Finset G} {P Z : Finset I} {A X : I → Finset G}
    {f : I → G} {s r : I} {k : G}

theorem Mobile.switch (a : Mobile v C k s P A) (hv : ∀ i g, 0 ≤ v i g)
    (pair : ∀ i ∈ P, i ≠ r → (A i).card = 2)
    (old : ∀ i, i ≠ s → (2 ≤ (X i).card ∧ X i ⊆ C) ∨ ∃ g ∉ C, X i = {g})
    (apart : ∀ i, i ≠ s → ∀ j, j ≠ s → i ≠ j → Disjoint (X i) (X j))
    (dest : ∀ i, i ≠ s → ∃ j, j ≠ r ∧ X i ⊆ A j)
    (bill : ∀ i, i ≠ s → Covers v C (A r) i (X i)) :
    Switch v C s r A := by
  apply Switch.of_packets hv old apart dest _ bill
  intro j hj
  by_cases he : j ∈ P
  · exact Or.inl ⟨by rw [pair _ he hj]; decide,(a.active _ he).2⟩
  exact Or.inr (a.bare j he)

theorem Mobile.switched_out (a : Mobile v C k s P A) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hr : r ∈ P) (pair : ∀ i ∈ P, i ≠ r → (A i).card = 2)
    (old : Switch v C s r A) (z : Shut v C k s A Z) : r ∉ Z := by
  classical
  let N (i : I) := univ.filter (fun j => AtBill v C k A i (A j))
  have hN (i j) : j ∈ N i ↔ AtBill v C k A i (A j) := by simp [N]
  have hsr : s ≠ r := fun e => a.hole (e.symm ▸ hr)
  have full (i) (D) (h : Covers v C (A r) i D) (hk : v i k ≤ value v i D) :
      AtBill v C k A i D := by
    refine ⟨⟨h.1,hk⟩,?_⟩
    intro j g hg
    by_cases hj : j = r
    · subst j; exact h.2 _ hg
    exact (a.small_head hv ht i j (fun hm => pair _ hm hj) g hg).trans (h.1 _ (hf i))
  have alt : Seats N (univ.erase s) (univ.erase r) := by
    apply old.seats hsr (fun i hi => (hN _ _).mpr (a.paid _ hi))
    intro i _ j h
    by_cases hk : v i k ≤ value v i (A j)
    · exact Or.inl ((hN _ _).mpr (full _ _ h hk))
    have hvk : v i k ≤ value v i (A s) := by simp [a.miss,value]
    have he := (lt_of_not_ge hk).le.trans hvk
    exact Or.inr ((hN _ _).mpr (full _ _
      ⟨fun _ ha => (h.1 _ ha).trans he,fun _ ha => (h.2 _ ha).trans he⟩ hvk))
  obtain ⟨T,ht',hs⟩ := alt.restrict (erase_subset_erase s (subset_univ Z))
  have hsub : T ⊆ Z.erase s := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp (hs.packets_subset hj)
    exact z.2 i (mem_of_mem_erase hi) _ ((hN _ _).mp hij)
  have he := eq_of_subset_of_card_le hsub hs.card_eq.le
  intro hrz
  exact notMem_erase _ _ (ht' (show r ∈ T by rw [he]; exact mem_erase.mpr ⟨hsr.symm,hrz⟩))

variable [Fintype G]

theorem Mobile.optional_low (a : Mobile v C k s P A) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (hr : r ∈ P) (h3 : (A r).card = 3) (pair : ∀ i ∈ P, i ≠ r → (A i).card = 2)
    (old : Switch v C s r A) :
    (P.biUnion A).card = 7 ∧ ∃ Z : Finset I, s ∈ Z ∧ r ∉ Z ∧ Low v k f A Z := by
  have h7 : (P.biUnion A).card = 7 := by
    rw [card_biUnion (a.disjoint P), ← add_sum_erase P (fun i => (A i).card) hr, h3,
      sum_eq_card_nsmul (b := 2) (fun i hi => pair i (mem_erase.mp hi).2 (mem_erase.mp hi).1),
      card_erase_of_mem hr, a.three]
    rfl
  obtain ⟨Z,z⟩ := a.shut hv h8 no no4
  have ho := a.switched_out hv hf ht hr pair old z
  have hl (i : I) (hi : i ∈ Z) := a.low z hv ht hi (fun j hj g hg =>
    (a.small_head hv ht i j (fun h => pair j h (fun e => ho (e ▸ hj))) g hg).trans
      (le_max_left _ _))
  exact ⟨h7,Z,z.1,ho,fun _ hi => (hl _ hi).1,fun _ hi => (hl _ hi).2.1,
    fun _ hi => (hl _ hi).2.2⟩

#print axioms Mobile.switched_out
#print axioms Mobile.optional_low
end EFXNPlusFive.FreeHole
