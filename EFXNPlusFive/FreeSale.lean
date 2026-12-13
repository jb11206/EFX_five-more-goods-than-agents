import EFXNPlusFive.MobileTriple

/-!
# A physical one-omission optimiser

The row s stays vacant. Index s records the unsold packet. A strict
sale lets us optimise over permutations of all labelled packets. At an
optimum every occupied buyer pays the unsold packet. In particular a
missing outside label would be a genuine mobile singleton.
-/

namespace EFXNPlusFive.FreeHole
open Finset

variable {I G : Type*} {v : I → G → ℝ} {C : Finset G} {P E : Finset I}
  {s : I} {A W X B : I → Finset G} {f : I → G} {J : Finset G}

def Improves (v : I → G → ℝ) (s : I) (A B : I → Finset G) : Prop :=
  (∀ i, i ≠ s → value v i (A i) ≤ value v i (B i)) ∧
  ∃ i, i ≠ s ∧ value v i (A i) < value v i (B i)

theorem Improves.trans (a : Improves v s A X) (b : Improves v s X B) :
    Improves v s A B := by
  obtain ⟨i, hi, hlt⟩ := a.2
  exact ⟨fun i hi => (a.1 i hi).trans (b.1 i hi), i, hi, hlt.trans_le (b.1 i hi)⟩

theorem optimise_omission [DecidableEq I] [Fintype I]
    (same : ∀ i, i ≠ s → X i = A i)
    (wanted : ∃ i, i ≠ s ∧ value v i (A i) < value v i (X s)) :
    ∃ σ : Equiv.Perm I, Improves v s A (fun i => X (σ i)) ∧
      ∀ i, i ≠ s → value v i (X (σ s)) ≤ value v i (X (σ i)) := by
  classical
  let all := univ.filter (fun σ : Equiv.Perm I => Improves v s A (fun i => X (σ i)))
  obtain ⟨j, hj, hw⟩ := wanted
  have hne : all.Nonempty := by
    refine ⟨Equiv.swap j s, mem_filter.mpr ⟨mem_univ _, ?_, j, hj, ?_⟩⟩
    · intro i hi
      by_cases hij : i = j
      · subst i; simpa using hw.le
      simp [Equiv.swap_apply_of_ne_of_ne hij hi, same _ hi]
    · simpa using hw
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image all
    (fun σ => ∑ i ∈ univ.erase s, value v i (X (σ i))) hne
  have h := (mem_filter.mp hσ).2
  refine ⟨σ, h, ?_⟩
  intro i hi
  by_contra hn
  let τ := (Equiv.swap i s).trans σ
  have hlt : value v i (X (σ i)) < value v i (X (τ i)) := by
    simpa [τ] using lt_of_not_ge hn
  have hb (k : I) (hk : k ≠ s) : value v k (X (σ k)) ≤ value v k (X (τ k)) := by
    by_cases hki : k = i
    · subst k; exact hlt.le
    simp [τ, Equiv.swap_apply_of_ne_of_ne hki hk]
  have hm : τ ∈ all :=
    mem_filter.mpr ⟨mem_univ _, h.trans ⟨hb, i, hi, hlt⟩⟩
  exact (hmax τ hm).not_gt (sum_lt_sum (fun k hk => hb k (mem_erase.mp hk).1)
    ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, hlt⟩)

/-- The trial shrinks only the unused packet at index s. -/
structure Trial (C : Finset G) (s : I) (E : Finset I) (A X : I → Finset G) :
    Prop extends Active C E A where
  here : s ∈ E
  sub : X s ⊆ A s
  same : ∀ i, i ≠ s → X i = A i
  small : ∀ i ∈ E, (X i).card = 2 ∨ ((X i).card = 3 ∧
    ∀ j ∈ E, j ≠ i → (X j).card = 2)

theorem Trial.subset (a : Trial C s E A X) (j : I) : X j ⊆ A j := by
  by_cases hj : j = s
  · subst j; exact a.sub
  rw [a.same j hj]

theorem Trial.outside (a : Trial C s E A X) (j : I) (hj : j ∉ E) :
    ∃ x, x ∉ C ∧ X j = {x} := by
  rw [a.same j (fun h => hj (h.symm ▸ a.here))]
  exact a.bare j hj

theorem Trial.keeps (a : Trial C s E A X) (x : G) (hx : x ∉ C) : ∃ i, x ∈ X i := by
  obtain ⟨i, hi⟩ := a.cover x
  have his : i ≠ s := fun h => hx (a.inside _ (h.symm ▸ a.here) hi)
  exact ⟨i, by rwa [a.same _ his]⟩

theorem mapped_mem (σ : Equiv.Perm I) (E : Finset I) (i : I) :
    i ∈ E.map σ.symm.toEmbedding ↔ σ i ∈ E := by
  constructor
  · intro h
    obtain ⟨j, _, rfl⟩ := mem_map.mp h
    simpa
  · exact fun hi => mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply _⟩

variable [DecidableEq G]

/-- A local interface: no pure omission satisfying the full physical
bills at the fixed vacancy. It can also be supplied without global Rank. -/
def Quiet (v : I → G → ℝ) (C : Finset G) (s : I) : Prop :=
  ∀ {k P B}, Mobile v C k s P B →
    (∀ i ∈ P, (B i).card = 2 ∨ ((B i).card = 3 ∧ ∀ j ∈ P, j ≠ i → (B j).card = 2)) →
    False

/-- A specified optional triple, so that restricted rank arguments
need only handle their actual trial and not all possible triples. -/
def Shape (T : Option (Finset G)) (P : Finset I) (B : I → Finset G) : Prop :=
  match T with
  | none => ∀ i ∈ P, (B i).card = 2
  | some U => ∃ u ∈ P, B u = U ∧ U.card = 3 ∧ ∀ j ∈ P, j ≠ u → (B j).card = 2

def QuietFor (v : I → G → ℝ) (C : Finset G) (s : I) (T : Option (Finset G)) : Prop :=
  ∀ {k P B}, Mobile v C k s P B → Shape T P B → False

theorem Quiet.localise (a : Quiet v C s) (T : Option (Finset G)) : QuietFor v C s T := by
  intro k P B b h
  apply a b
  cases T with
  | none => exact fun i hi => Or.inl (h i hi)
  | some U =>
      obtain ⟨u, hu, he, hc, hp⟩ := h
      intro i hi
      by_cases hei : i = u
      · subst i; exact Or.inr ⟨by rwa [he], hp⟩
      · exact Or.inl (hp i hi hei)

omit [DecidableEq G] in
theorem Shape.move {T : Option (Finset G)} (h : Shape T E X) (σ : Equiv.Perm I) :
    Shape T (E.map σ.symm.toEmbedding) (fun i => X (σ i)) := by
  cases T with
  | none => exact fun i hi => h _ ((mapped_mem σ E i).1 hi)
  | some U =>
      obtain ⟨u, hu, he, hc, hp⟩ := h
      refine ⟨σ.symm u, (mapped_mem σ E _).2 (by simpa using hu),
        by simpa using he, hc, ?_⟩
      exact fun j hj hne => hp _ ((mapped_mem σ E _).1 hj)
        (fun e => hne (σ.injective (e.trans (σ.apply_symm_apply _).symm)))

theorem quiet_of_rank [Fintype G] [Fintype I] [DecidableEq I]
    (a : PaidThree v C P W) (rank : Rank v C f) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) : Quiet v C s := by
  intro k P' B b hsmall
  obtain ⟨i, hi⟩ := a.outside k b.extra
  have hip : i ∉ P := fun h => b.extra ((a.active i h).2 hi)
  obtain ⟨x, _, hx⟩ := a.bare i hip
  rw [hx, mem_singleton] at hi
  have hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k :=
    ⟨i, fun g hg => by simpa [hx, hi, value] using a.paid i g hg⟩
  apply b.pairs_exit rank hv h8 hw no no4
  intro j hj
  rcases hsmall j hj with h | ⟨h, hp⟩
  · exact h
  · exact (b.triple_exit rank hv h8 hw no no4 hj h hp).elim

theorem Trial.omission [Fintype I] [DecidableEq I] (a : Trial C s E A X)
    {T : Option (Finset G)} (quiet : QuietFor v C s T) (shape : Shape T E X)
    (floor : ∀ i, i ≠ s → ∀ g ∈ C, v i g ≤ value v i (A i))
    (heads : ∀ i, i ≠ s → ∀ j g, g ∈ X j → value v i ((X j).erase g) ≤ value v i (A i))
    (wanted : ∃ i, i ≠ s ∧ value v i (A i) < value v i (X s)) :
    ∃ σ : Equiv.Perm I, Improves v s A (fun i => X (σ i)) ∧ σ s ∈ E ∧
      ∀ i, i ≠ s → value v i (X (σ s)) ≤ value v i (X (σ i)) := by
  obtain ⟨σ, gain, paid⟩ := optimise_omission a.same wanted
  refine ⟨σ, gain, ?_, paid⟩
  by_contra hn
  obtain ⟨k, hkc, hk⟩ := a.outside _ hn
  have small (i : I) (hi : i ∈ E.map σ.symm.toEmbedding) :
      (X (σ i)).card = 2 ∨ ((X (σ i)).card = 3 ∧
        ∀ j ∈ E.map σ.symm.toEmbedding, j ≠ i → (X (σ j)).card = 2) := by
    rcases a.small _ ((mapped_mem σ E i).1 hi) with h | ⟨h, hp⟩
    · exact Or.inl h
    exact Or.inr ⟨h, fun j hj hji => hp _ ((mapped_mem σ E j).1 hj) (σ.injective.ne hji)⟩
  apply quiet (k := k) (P := E.map σ.symm.toEmbedding) (B := fun i => X (σ i)) _ (shape.move σ)
  refine ⟨by rw [card_map, a.three], fun h => hn ((mapped_mem σ E s).1 h),
    hkc, hk, ?_, fun i hi => a.outside _ (fun h => hi ((mapped_mem σ E i).2 h)), ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, (a.subset _).trans (a.inside _ ((mapped_mem σ E i).1 hi))⟩
    rcases small i hi with h | ⟨h, _⟩ <;> omega
  · intro x hx
    obtain ⟨i, hi⟩ := a.keeps x hx
    exact ⟨σ.symm i, by simpa using hi⟩
  · exact fun i j g hi hj => σ.injective (a.unique _ _ _ (a.subset _ hi) (a.subset _ hj))
  · intro i hi
    refine ⟨⟨fun g hg => (floor i hi g hg).trans (gain.1 i hi), ?_⟩,
      fun j g hg => (heads i hi _ _ hg).trans (gain.1 i hi)⟩
    simpa [hk, value] using paid i hi

#print axioms optimise_omission
#print axioms quiet_of_rank
#print axioms Trial.omission
end EFXNPlusFive.FreeHole
