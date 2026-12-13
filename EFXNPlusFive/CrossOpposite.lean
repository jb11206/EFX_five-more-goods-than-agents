import EFXNPlusFive.CrossReturns

/-!
# A real opposite arm

Append the original spare to the old right pair while placing U in
the vacancy. Failure supplies a strict two-good objection. At every
right descendant all heads are affordable by an actual two-pair
return. The head L is also affordable everywhere else, by rejection
of the terminal pool. Thus a genuine objection b+ℓ remains on the
other side, outside the entire right cone.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U D J K L : Finset G} {P E Z : Finset I}
  {s t r e p q i j : I} {N W B X : I → Finset G} {f : I → G} {d x y b l m : G}
  [DecidableEq G] [DecidableEq I] [Fintype I]

omit [Fintype I] in
theorem append_free [Fintype G] (hv : ∀ i g, 0 ≤ v i g)
    (uniq : ∀ i j g, g ∈ X i → g ∈ X j → i = j)
    (free : ∀ i, d ∉ X i) (cover : ∀ g, g ≠ d → ∃ i, g ∈ X i)
    (efx : LiteralEFX v X)
    (paid : ∀ i, ∀ g ∈ insert d (X q),
      value v i ((insert d (X q)).erase g) ≤ value v i (X i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  let A (i : I) := if i = q then insert d (X i) else X i
  have aq : A q = insert d (X q) := ite_eq_left rfl
  have ao (i : I) (hi : i ≠ q) : A i = X i := ite_eq_right hi
  have sub (i : I) : X i ⊆ A i := by
    by_cases hi : i = q
    · subst i; rw [aq]; exact subset_insert _ _
    rw [ao _ hi]
  have who (i : I) (hi : d ∈ A i) : i = q :=
    by_contra fun hn => free i (by rwa [← ao i hn])
  have other (i : I) (g : G) (hg : g ≠ d) (hi : g ∈ A i) : g ∈ X i := by
    by_cases h : i = q
    · subst i; rw [aq] at hi; exact (mem_insert.mp hi).resolve_left hg
    rwa [ao _ h] at hi
  apply exists_efx_of_bundles v A
  · intro g
    by_cases hg : g = d
    · exact ⟨q, by rw [aq, hg]; exact mem_insert_self _ _⟩
    obtain ⟨i, hi⟩ := cover g hg
    exact ⟨i, sub _ hi⟩
  · intro i j g hi hj
    by_cases hg : g = d
    · subst g; exact (who _ hi).trans (who _ hj).symm
    exact uniq _ _ _ (other i g hg hi) (other j g hg hj)
  · intro i j g hg
    apply le_trans _ (value_mono_of_nonnegative v hv i (sub i))
    by_cases hj : j = q
    · subst j; rw [aq] at hg ⊢; exact paid _ _ hg
    rw [ao _ hj] at hg ⊢
    exact efx _ _ _ hg

theorem Cross.supports (a : Cross v C s N U r E B Z e) (hf : Floor v C s N) :
    ∃ i, ∀ g ∈ C, v i g ≤ value v i U := by
  obtain ⟨i, hi, hlt⟩ := a.wanted
  exact ⟨i, fun g hg => (hf i hi g hg).trans hlt.le⟩

theorem Arms.old_three (a : Arms v C s P N U r E B Z e p q t d x y b L)
    (n : Inventory C s P N) : insert b L ⊆ C \ U := by
  rw [← a.right_pool]
  intro g hg
  rcases mem_insert.mp hg with h | h
  · subst g
    exact mem_sdiff.mpr ⟨n.quartet.2 (by rw [a.original]; exact mem_insert_self _ _), a.fresh⟩
  · exact mem_sdiff.mpr ⟨(n.pair q a.other).2 h,
      fun hm => a.qs n (n.unique _ _ _ h (a.sub hm))⟩

theorem Arms.descendant (a : Arms v C s P N U r E B Z e p q t d x y b L)
    (n : Chosen v C W s P N) (h8 : C.card = 8) (hv : ∀ i g, 0 ≤ v i g)
    (hf : Floor v C s N) (path : Walk (edge v s N) q i)
    (hJ : J ⊆ insert b L) (h2 : J.card = 2) :
    value v i J ≤ value v i (N i) := by
  apply n.own h8 hv a.sub _ a.fresh (a.supports hf) a.other path _ h2
  · rw [a.original]; exact mem_insert_self _ _
  · rwa [a.right_pool]

theorem Arms.cost (a : Arms v C s P N U r E B Z e p q t d x y b L)
    (hf : Floor v C s N) (hu : Covers v C U s U) (i : I) :
    Covers v C U i (offer s N U i) := by
  by_cases hi : i = s
  · subst i; rwa [offer_here]
  rw [offer_off _ hi]
  exact a.before hf i hi

theorem Arms.pool_pair (a : Arms v C s P N U r E B Z e p q t d x y b L)
    (n : Chosen v C W s P N) (h8 : C.card = 8) (hv : ∀ i g, 0 ≤ v i g)
    (generic : ∀ i, Function.Injective (value v i)) (hf : Floor v C s N)
    (hu : Covers v C U s U) (i : I) :
    value v i L ≤ value v i (offer s N U i) := by
  by_cases hi : i ∈ Z
  · have h := a.reject hv hi (a.cost hf hu i) (notMem_erase s Z)
    rw [a.new_pool] at h
    exact (value_mono_of_nonnegative v hv i (subset_insert y L)).trans h.le
  have his : i ≠ s := fun h => hi (h.symm ▸ a.side.hole)
  rw [offer_off _ his]
  exact a.descendant n h8 hv hf (a.dominates n.toInventory generic hi) (subset_insert _ _) a.count

structure Opposite (v : I → G → ℝ) (C : Finset G) (s : I) (P : Finset I)
    (N : I → Finset G) (U : Finset G) (r : I) (E : Finset I) (B : I → Finset G)
    (Z : Finset I) (e p q t : I) (d x y b l m : G) (α : I) :
    Prop extends Arms v C s P N U r E B Z e p q t d x y b {l,m} where
  distinctLabels : l ≠ m
  inside_arm : α ∈ Z
  separate : ¬ Walk (edge v s N) q α
  dear : value v α (offer s N U α) < value v α {b,l}

variable [Fintype G]

theorem Arms.opposite (a : Arms v C s P N U r E B Z e p q t d x y b L)
    (n : Chosen v C W s P N) (h8 : C.card = 8) (hv : ∀ i g, 0 ≤ v i g)
    (generic : ∀ i, Function.Injective (value v i)) (hf : Floor v C s N)
    (hu : Covers v C U s U) (no : ¬∃ m : OwnerMap I G, IsEFX v m) :
    ∃ l m α, L = {l,m} ∧ Opposite v C s P N U r E B Z e p q t d x y b l m α := by
  obtain ⟨X, free, cover⟩ := a.placement hv hf n.toInventory hu a.original a.fresh
  have loss : ¬ ∀ i, ∀ g ∈ insert d (offer s N U q),
      value v i ((insert d (offer s N U q)).erase g) ≤ value v i (offer s N U i) :=
    fun h => no (append_free hv X.unique free cover X.efx h)
  rw [offer_off _ (a.qs n.toInventory), a.right_pool] at loss
  push Not at loss
  obtain ⟨α, m, hm, hlt⟩ := loss
  have hmb : m ≠ b := by
    intro h
    subst m
    rw [erase_insert a.bn] at hlt
    exact hlt.not_ge (a.pool_pair n h8 hv generic hf hu α)
  have hmL := (mem_insert.mp hm).resolve_left hmb
  have hc : (L.erase m).card = 1 := by rw [card_erase_of_mem hmL, a.count]
  obtain ⟨l, hl⟩ := card_eq_one.mp hc
  have hle := mem_erase.mp (show l ∈ L.erase m by rw [hl]; exact mem_singleton_self _)
  have hL : L = {l,m} := by rw [pair_comm, ← hl, insert_erase hmL]
  have hsep : ¬ Walk (edge v s N) q α := by
    intro path
    have hαs : α ≠ s := by
      rcases path.cases_tail with h | ⟨_, _, h⟩
      · exact h ▸ a.qs n.toInventory
      · exact h.2.1
    rw [offer_off _ hαs] at hlt
    exact hlt.not_ge (a.descendant n h8 hv hf path (erase_subset _ _)
      (by rw [card_erase_of_mem hm, card_insert_of_notMem a.bn, a.count]))
  have hα : α ∈ Z := by_contra fun h => hsep (a.dominates n.toInventory generic h)
  rw [erase_insert_of_ne (Ne.symm hmb), hl] at hlt
  exact ⟨l, m, α, hL, hL ▸ a, hle.1, hα, hsep, hlt⟩

#print axioms append_free
#print axioms Arms.opposite
end EFXNPlusFive.FreeHole
