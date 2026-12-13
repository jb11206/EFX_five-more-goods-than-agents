import EFXNPlusFive.CrossSplice
import EFXNPlusFive.FreeTandem

/-!
# The two physical stock sets at H(U)

Exterior labels are precisely those failing every H(U) test on X.
They are all seated in the original exterior except w, and all
seated in either terminal exterior except the current pair owner.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J L : Finset G} {P E Z X Y : Finset I}
  {s t r e p q i j α w : I} {N W B R A : I → Finset G} {f : I → G} {z d x y b l m : G}
  [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]

noncomputable def outerS (v : I → G → ℝ) (C U : Finset G) (X : Finset I) : Finset G :=
  (univ \ C) \ X.biUnion (headS v C U)

omit [DecidableEq I] [Fintype I] in
@[simp] theorem mem_outerS :
    z ∈ outerS v C U X ↔ z ∉ C ∧ z ∉ X.biUnion (headS v C U) := by
  simp [outerS]

omit [DecidableEq I] [Fintype I] in
theorem outerS_split (v : I → G → ℝ) (C U : Finset G) (X : Finset I) :
    outerS v C U X ∪ X.biUnion (headS v C U) = univ \ C ∧
    Disjoint (outerS v C U X) (X.biUnion (headS v C U)) := by
  refine ⟨sdiff_union_of_subset ?_, sdiff_disjoint⟩
  intro g hg
  obtain ⟨_, _, hm⟩ := mem_biUnion.mp hg
  exact mem_sdiff.mpr ⟨mem_univ _, (mem_headS.mp hm).1⟩

omit [DecidableEq I] [Fintype I] in
theorem outerS_lt (hz : z ∈ outerS v C U X) (hi : i ∈ X)
    {D : Finset G} (hc : Covers v C U i D) : v i z < value v i D := by
  obtain ⟨hn, he⟩ := mem_outerS.mp hz
  by_contra h
  have hl : value v i D ≤ value v i {z} := by simpa [value] using le_of_not_gt h
  exact he (mem_biUnion.mpr ⟨i, hi, mem_headS.mpr ⟨hn,
    fun _ hx => (hc.1 _ hx).trans hl, fun _ hx => (hc.2 _ hx).trans hl⟩⟩)

omit [Fintype I] in
theorem Chamber.exterior (c : Chamber v C U s r p Z E X B)
    (a : Active C E R) (hs : ∀ i ∈ X, R i = B i)
    (hi : i ∉ X) (he : i ∉ E) :
    ∃ g ∈ outerS v C U X, R i = {g} := by
  obtain ⟨g, hg, hgr⟩ := a.bare i he
  refine ⟨g, mem_outerS.mpr ⟨hg, ?_⟩, hgr⟩
  rw [← c.labels]
  intro hm
  obtain ⟨j, hj, hjg⟩ := mem_biUnion.mp hm
  have hjx := (mem_sdiff.mp hj).1
  have hij := a.unique i j g (by rw [hgr]; exact mem_singleton_self _)
    (by rw [hs j hjx]; exact hjg)
  exact hi (hij.symm ▸ hjx)

omit [Fintype I] in
theorem Chamber.position (c : Chamber v C U s r p Z E X B)
    (a : Active C E R) (hs : ∀ i ∈ X, R i = B i) (hz : z ∈ outerS v C U X) :
    ∃ j ∉ X, j ∉ E ∧ R j = {z} := by
  obtain ⟨hg, hn⟩ := mem_outerS.mp hz
  obtain ⟨j, hj⟩ := a.cover z
  have hjE : j ∉ E := fun h => hg (a.inside j h hj)
  have hjX : j ∉ X := by
    intro hm
    apply hn
    rw [← c.labels]
    exact mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨hm, hjE⟩, hs _ hm ▸ hj⟩
  obtain ⟨g, _, he⟩ := a.bare j hjE
  have heq : z = g := mem_singleton.mp (he ▸ hj)
  exact ⟨j, hjX, hjE, by rw [he, heq]⟩

theorem Corridor.exterior (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w) :
    e ∉ X := fun h => a.out (a.chamber.sub h)

theorem Corridor.old_stock (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (n : Inventory C s P N) (hf : Floor v C s N) :
    z ∈ outerS v C U X ↔ ∃ i ∉ X, i ≠ w ∧ N i = {z} := by
  constructor
  · intro hz
    obtain ⟨j, hj, hjE, hej⟩ := a.chamber.position a.toActive (fun _ _ => rfl) hz
    obtain ⟨i, hi⟩ := n.cover z
    have hn := (mem_outerS.mp hz).1
    have his : i ≠ s := fun h => hn (n.quartet.2 (h ▸ hi))
    have hip : i ∉ P := fun h => hn ((n.pair _ h).2 hi)
    obtain ⟨g, _, he⟩ := n.bare i his hip
    have hg : z = g := mem_singleton.mp (he ▸ hi)
    have hne : N i = {z} := by rw [he, hg]
    have hix : i ∉ X := by
      intro h
      -- The old receipt, not the current one, must clear the old head bill.
      exact (mem_outerS.mp hz).2 (mem_biUnion.mpr ⟨i, h,
        mem_headS.mpr ⟨hn, hne ▸ a.before hf i his⟩⟩)
    have hm : i ∈ lifted X E N B := mem_lifted.mpr ⟨hix, j,
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hj⟩, hjE⟩, hne.trans hej.symm⟩
    rw [a.moved] at hm
    exact ⟨i, hix, (mem_erase.mp hm).1, hne⟩
  · rintro ⟨i, hi, hiw, he⟩
    obtain ⟨_, j, hj, heq⟩ := mem_lifted.mp (a.lift hi hiw)
    obtain ⟨hjK, hjE⟩ := mem_sdiff.mp hj
    obtain ⟨g, hg, hgb⟩ :=
      a.chamber.exterior a.toActive (fun _ _ => rfl) (mem_sdiff.mp hjK).2 hjE
    exact (singleton_inj.mp (hgb.symm.trans (heq.symm.trans he))) ▸ hg

theorem Corridor.freight_of (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (u : Active C E R) (same : ∀ i ∈ X, R i = B i) (pair : R e = B e) :
    Freight X (outerS v C U X) (B e) R := by
  have pure (i : I) (hi : i ∉ X) (hie : i ≠ e) :=
    a.chamber.exterior u same hi (a.pure_at hi hie)
  refine ⟨⟨e, a.exterior, pair, pure⟩, ?_, fun i _ j _ => u.unique i j⟩
  intro g
  constructor
  · intro hg
    rcases mem_union.mp hg with h | h
    · obtain ⟨j, hj, _, he⟩ := a.chamber.position u same h
      exact ⟨j, hj, by rw [he]; exact mem_singleton_self _⟩
    · exact ⟨e, a.exterior, by rw [pair]; exact h⟩
  · rintro ⟨i, hi, hg⟩
    by_cases hie : i = e
    · subst i; exact mem_union_right _ (pair ▸ hg)
    obtain ⟨x, hx, he⟩ := pure i hi hie
    rw [he, mem_singleton] at hg
    exact mem_union_left _ (hg.symm ▸ hx)

theorem Corridor.freight (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w) :
    Freight X (outerS v C U X) (B e) B :=
  a.freight_of a.toActive (fun _ _ => rfl) rfl

theorem Corridor.tandem (a : Corridor v C s P N U r E B Z e p q t d x y b l m α X w)
    (u : Splice v C E X e w B R) (hz : R w = {z}) :
    z ∈ outerS v C U X ∧
      Tandem X ((outerS v C U X).erase z) (B e) (B s) (Function.update R w (B s)) := by
  apply (a.freight_of u.toActive u.same u.pair).replace a.root a.pair_size.ge hz
  apply disjoint_left.mpr
  intro g hgs hg
  rcases mem_union.mp hg with h | h
  · exact (mem_outerS.mp h).1 (a.inside s a.first.1 hgs)
  · exact a.es (a.unique _ _ _ h hgs)

#print axioms Corridor.old_stock
#print axioms Corridor.tandem
end EFXNPlusFive.FreeHole
