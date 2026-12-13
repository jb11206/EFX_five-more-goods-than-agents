import EFXNPlusFive.CrossBasic

/-!
# Support classes of the three physical complements of U

A complement available in two classes can accompany any requested
inner row. Otherwise every supported label belongs to just one class.
At each row some U label then strictly beats all Y labels. When three
classes occur, at least two labels do so at either initial hole.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t h : I} {R A : I → Finset G} {k z g u f y α β : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]


def Universal (v : I → G → ℝ) (C U S T : Finset G) (X : Finset I) (g : G) : Prop :=
  g ∈ U ∧ ∀ i ∈ X, ∃ j ∈ X, ¬ Parallel (jGraph v C S T) X i j ∧ Clears v C S j (U.erase g)

def Confined (v : I → G → ℝ) (C U S T : Finset G) (X : Finset I) : Prop :=
  ∀ g ∈ U, ∀ i ∈ X, ∀ j ∈ X, Clears v C S i (U.erase g) →
    Clears v C S j (U.erase g) → Parallel (jGraph v C S T) X i j

theorem Network.split_support (a : Network v C U S T X) :
    (∃ g, Universal v C U S T X g) ∨ Confined v C U S T X := by
  by_cases h : Confined v C U S T X
  · exact Or.inr h
  unfold Confined at h
  push Not at h
  obtain ⟨g, hg, i, hi, j, hj, hs, ht, sep⟩ := h
  refine Or.inl ⟨g, hg, ?_⟩
  intro t htx
  by_cases hti : Parallel (jGraph v C S T) X t i
  · exact ⟨j, hj, fun htj => sep (a.low.trans htx hti.symm htj), ht⟩
  exact ⟨i, hi, hti, hs⟩

omit [DecidableEq I] [Fintype G] in
theorem pair_remainder (hc : U.card = 3) (hf : f ∈ U) (hg : g ∈ U) (hfg : f ≠ g) :
    ∃ u ∈ U, u ≠ f ∧ g ≠ u ∧ U.erase f = {g,u} := by
  have hgf : g ∈ U.erase f := mem_erase.mpr ⟨hfg.symm, hg⟩
  have he : ((U.erase f).erase g).card = 1 := by
    rw [card_erase_of_mem hgf, card_erase_of_mem hf, hc]
  obtain ⟨u, hu⟩ := card_eq_one.mp he
  have hm : u ∈ (U.erase f).erase g := by rw [hu]; exact mem_singleton_self _
  obtain ⟨hug, huf⟩ := mem_erase.mp hm
  exact ⟨u, mem_of_mem_erase huf, (mem_erase.mp huf).1, hug.symm, by rw [← hu, insert_erase hgf]⟩

omit [DecidableEq I] [Fintype G] in
theorem pair_price (v : I → G → ℝ) (i : I) (h : g ≠ u) :
    value v i {g,u} = v i g + v i u := by
  simp [value, h]

omit [DecidableEq I] in
theorem Court.best_drop (a : Court v C U S T X D Y R z k)
    (hf : f ∈ U) (hg : g ∈ U) (hfg : f ≠ g)
    (h : Covers v C U i (U.erase f)) : v i f < v i g := by
  have hle := h.2 g hg
  have he : U.erase g ≠ U.erase f := by
    intro h'
    have hm := mem_erase.mpr ⟨hfg, hf⟩
    rw [h'] at hm
    exact notMem_erase _ _ hm
  have hlt := lt_of_le_of_ne hle ((a.generic i).ne he)
  have h₁ : v i f + value v i (U.erase f) = value v i U :=
    add_sum_erase U (v i) hf
  have h₂ : v i g + value v i (U.erase g) = value v i U :=
    add_sum_erase U (v i) hg
  linarith

theorem Court.external_gain (a : Court v C U S T X D Y R z k)
    (hi : i ∈ X) (hj : j ∈ X) (sep : ¬ Parallel (jGraph v C S T) X i j)
    (hg : g ∈ U) (support : Clears v C S j (U.erase g))
    (hgu : g ≠ u) (pay : Clears v C S i {g,u}) :
    ∀ y ∈ Y, v i y < v i u := by
  intro y hy
  have hgy : g ≠ y := fun h => disjoint_left.mp a.sepY hg (h.symm ▸ hy)
  have hlt := (a.mixed hi hj sep hg support hy).lt (pay.at a.cost)
  rw [pair_price _ _ hgy, pair_price _ _ hgu] at hlt
  exact lt_of_add_lt_add_left hlt

theorem Court.one_heavy (a : Court v C U S T X D Y R z k)
    (h : Confined v C U S T X) (hi : i ∈ X) :
    ∃ u ∈ U, ∀ y ∈ Y, v i y < v i u := by
  obtain ⟨j, hj, sep⟩ := a.partner hi
  obtain ⟨g, hg, hg'⟩ := a.attain _ hj
  obtain ⟨f, hf, hf'⟩ := a.attain _ hi
  have pg := a.charge _ hj _ hg'
  have pf := a.charge _ hi _ hf'
  have hfg : f ≠ g := fun he => sep (h _ hg _ hi _ hj (he ▸ pf) pg)
  obtain ⟨u, hu, _, hgu, he⟩ := pair_remainder a.retained.1 hf hg hfg
  exact ⟨u, hu, a.external_gain hi hj sep hg pg hgu (he ▸ pf)⟩

theorem Court.two_heavy (a : Court v C U S T X D Y R z k)
    (h : Confined v C U S T X) (hi : i ∈ X) (hj : j ∈ X)
    (hij : ¬ Parallel (jGraph v C S T) X i j)
    (more : ¬Duet (jGraph v C S T) X i j) :
    ∃ g ∈ U, ∃ u ∈ U, g ≠ u ∧ (∀ y ∈ Y, v i y < v i g) ∧ ∀ y ∈ Y, v i y < v i u := by
  have third : ∃ t ∈ X, ¬ Parallel (jGraph v C S T) X i t ∧ ¬ Parallel (jGraph v C S T) X j t := by
    by_contra hn
    push Not at hn
    exact more ⟨hi, hj, hij, fun t ht => or_iff_not_imp_left.mpr (hn t ht)⟩
  obtain ⟨t, ht, hit, hjt⟩ := third
  obtain ⟨f, hf, hf'⟩ := a.attain _ hi
  obtain ⟨g, hg, hg'⟩ := a.attain _ hj
  obtain ⟨u, hu, hu'⟩ := a.attain _ ht
  have pf := a.charge _ hi _ hf'
  have pg := a.charge _ hj _ hg'
  have pu := a.charge _ ht _ hu'
  have hfg : f ≠ g := fun he => hij (h _ hg _ hi _ hj (he ▸ pf) pg)
  have hfu : f ≠ u := fun he => hit (h _ hu _ hi _ ht (he ▸ pf) pu)
  have hgu : g ≠ u := fun he => hjt (h _ hu _ hj _ ht (he ▸ pg) pu)
  have eq : ({g,u} : Finset G) = U.erase f := eq_of_subset_of_card_le
    (insert_subset (mem_erase.mpr ⟨hfg.symm, hg⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨hfu.symm, hu⟩)))
    (by rw [card_pair hgu, card_erase_of_mem hf, a.retained.1])
  have eq' : ({u,g} : Finset G) = U.erase f := by rw [pair_comm, eq]
  exact ⟨g, hg, u, hu, hgu, a.external_gain hi ht hit hu pu hgu.symm (eq'.symm ▸ pf),
    a.external_gain hi hj hij hg pg hgu (eq.symm ▸ pf)⟩

/-- A supported label is mixed-low everywhere provided it is the
only support of its class. The other class may have several supports. -/
theorem Court.single_mixed (a : Court v C U S T X D Y R z k)
    (hg : g ∈ U) (hj : j ∈ X) (pg : Clears v C S j (U.erase g))
    (sole : ∀ i ∈ X, Parallel (jGraph v C S T) X j i →
      ∀ f ∈ U, Clears v C S i (U.erase f) → f = g)
    (hi : i ∈ X) (hy : y ∈ Y) : Below v C z i {g,y} := by
  by_cases sep : Parallel (jGraph v C S T) X i j
  · obtain ⟨t, ht, different⟩ := a.partner hi
    obtain ⟨f, hf, hf'⟩ := a.attain _ ht
    have pf := a.charge _ ht _ hf'
    have hfy : f ≠ y := fun h => disjoint_left.mp a.sepY hf (h.symm ▸ hy)
    have hgy : g ≠ y := fun h => disjoint_left.mp a.sepY hg (h.symm ▸ hy)
    obtain ⟨u, hu, hu'⟩ := a.attain _ hi
    have hug := sole i hi sep.symm u hu (a.charge _ hi _ hu')
    subst u
    apply (a.mixed hi ht different hf pf hy).down
    rw [pair_price _ _ hgy, pair_price _ _ hfy]
    by_cases hgf : g = f
    · rw [hgf]
    exact add_le_add_left (a.best_drop hg hf hgf hu').le _
  exact a.mixed hi hj sep hg pg hy

theorem Court.all_mixed (a : Court v C U S T X D Y R z k)
    (uni : Universal v C U S T X g) (hi : i ∈ X) (hy : y ∈ Y) :
    Below v C z i {g,y} := by
  obtain ⟨j, hj, sep, pg⟩ := uni.2 i hi
  exact a.mixed hi hj sep uni.1 pg hy

#print axioms Network.split_support
#print axioms Court.one_heavy
#print axioms Court.two_heavy
#print axioms Court.single_mixed
end EFXNPlusFive.FreeHole
