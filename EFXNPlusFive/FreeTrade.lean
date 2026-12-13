import EFXNPlusFive.FreeSale

/-!
# Restoring the unsold packet and the residual stock

The omitted active packet and the unsold part of the old pool are
physically disjoint. Reuniting them at the vacancy supplies one new
active partition; every other label follows the actual permutation.
-/

namespace EFXNPlusFive.FreeHole
open Finset

variable {I G : Type*} {v : I → G → ℝ} {C : Finset G} {E E' : Finset I}
  {s : I} {A X B : I → Finset G} {σ : Equiv.Perm I}

structure Trade (v : I → G → ℝ) (C : Finset G) (s : I) (E : Finset I)
    (A X : I → Finset G) (E' : Finset I) (B : I → Finset G) (σ : Equiv.Perm I) :
    Prop extends Active C E' B where
  hole : s ∈ E'
  mark : ∀ i, i ∈ E' ↔ σ i ∈ E
  off : ∀ i, i ≠ s → B i = X (σ i)
  stock : X (σ s) ⊆ B s
  count : (B s).card = (X (σ s)).card + ((A s).card - (X s).card)
  gain : Improves v s A B
  bought : ∀ i, i ≠ s → value v i (X (σ s)) ≤ value v i (B i)

theorem Trade.omit (a : Trade v C s E A X E' B σ) : σ s ∈ E := (a.mark s).1 a.hole

variable [DecidableEq G]

theorem Trial.heads (a : Trial C s E A X) (hv : ∀ i g, 0 ≤ v i g)
    (floor : ∀ i, i ≠ s → ∀ g ∈ C, v i g ≤ value v i (A i))
    (big : ∀ i, i ≠ s → ∀ j ∈ E, (X j).card = 3 →
      ∀ g ∈ X j, value v i ((X j).erase g) ≤ value v i (A i)) :
    ∀ i, i ≠ s → ∀ j g, g ∈ X j → value v i ((X j).erase g) ≤ value v i (A i) := by
  intro i hi j g hg
  by_cases hj : j ∈ E
  · rcases a.small j hj with h | ⟨h, _⟩
    · have h1 : ((X j).erase g).card = 1 := by rw [card_erase_of_mem hg, h]
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have hmem : x ∈ X j := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _)
      simpa [hx, value] using floor i hi x (a.inside _ hj (a.subset _ hmem))
    · exact big i hi j hj h g hg
  obtain ⟨x, _, he⟩ := a.outside j hj
  rw [he, mem_singleton] at hg
  rw [he, hg, erase_singleton]
  simpa [value] using value_nonnegative v hv i (A i)

variable [DecidableEq I] [Fintype I]

theorem Trial.trade (a : Trial C s E A X) (hv : ∀ i g, 0 ≤ v i g)
    {T : Option (Finset G)} (quiet : QuietFor v C s T) (shape : Shape T E X)
    (floor : ∀ i, i ≠ s → ∀ g ∈ C, v i g ≤ value v i (A i))
    (big : ∀ i, i ≠ s → ∀ j ∈ E, (X j).card = 3 →
      ∀ g ∈ X j, value v i ((X j).erase g) ≤ value v i (A i))
    (wanted : ∃ i, i ≠ s ∧ value v i (A i) < value v i (X s)) :
    ∃ E' B σ, Trade v C s E A X E' B σ := by
  obtain ⟨σ, gain, hs, paid⟩ := a.omission quiet shape floor (a.heads hv floor big) wanted
  let D := A s \ X s
  have hD : D ⊆ C := sdiff_subset.trans (a.inside _ a.here)
  have hd (j : I) : Disjoint (X j) D := by
    by_cases hj : j = s
    · subst j; exact disjoint_sdiff
    exact disjoint_left.mpr (fun {_} h h' => hj (a.unique _ _ _
      (a.subset j h) (mem_sdiff.mp h').1))
  let B (i : I) := if i = s then X (σ s) ∪ D else X (σ i)
  have hBs : B s = X (σ s) ∪ D := ite_eq_left rfl
  have hBo (i : I) (hi : i ≠ s) : B i = X (σ i) := ite_eq_right hi
  have hsub (i : I) : X (σ i) ⊆ B i := by
    by_cases hi : i = s
    · subst i; rw [hBs]; exact subset_union_left
    rw [hBo i hi]
  let E' := E.map σ.symm.toEmbedding
  have hm (i : I) : i ∈ E' ↔ σ i ∈ E := mapped_mem σ E i
  have hse : s ∈ E' := (hm _).2 hs
  have hgain : Improves v s A B := by
    obtain ⟨j, hj, hlt⟩ := gain.2
    exact ⟨fun i hi => by rw [hBo _ hi]; exact gain.1 i hi,
      j, hj, by rw [hBo _ hj]; exact hlt⟩
  have hc (i : I) (hi : i ∈ E') : X (σ i) ⊆ C :=
    (a.subset _).trans (a.inside _ ((hm _).1 hi))
  have haway (i : I) (hi : i ≠ s) (g : G) (hg : g ∈ B i) : g ∉ B s := by
    rw [hBo _ hi] at hg
    rw [hBs]
    intro hx
    rcases mem_union.mp hx with hx | hx
    · exact hi (σ.injective (a.unique _ _ _ (a.subset _ hg) (a.subset _ hx)))
    · exact disjoint_left.mp (hd _) hg hx
  refine ⟨E', B, σ, ⟨by unfold E'; rw [card_map, a.three], ?_, ?_, ?_, ?_⟩, hse,
    hm, hBo, hsub s, ?_, hgain, fun i hi => by rw [hBo i hi]; exact paid i hi⟩
  · intro i hi
    by_cases hh : i = s
    · subst i; rw [hBs]; exact union_subset (hc s hi) hD
    rw [hBo i hh]; exact hc i hi
  · intro i hi
    rw [hBo i (fun h => hi (h.symm ▸ hse))]
    exact a.outside _ (fun h => hi ((hm _).2 h))
  · intro g
    obtain ⟨j, hj⟩ := a.cover g
    by_cases hx : g ∈ X j
    · exact ⟨σ.symm j, hsub _ (by simpa using hx)⟩
    have hjs : j = s := by_contra (fun hn => hx (by rwa [a.same _ hn]))
    subst j
    exact ⟨s, by rw [hBs]; exact mem_union_right _ (mem_sdiff.mpr ⟨hj, hx⟩)⟩
  · intro i j g hi hj
    by_cases his : i = s
    · subst i
      exact by_contra (fun hn => haway j (Ne.symm hn) g hj hi)
    by_cases hjs : j = s
    · subst j; exact (haway i his g hi hj).elim
    rw [hBo i his] at hi
    rw [hBo j hjs] at hj
    exact σ.injective (a.unique _ _ _ (a.subset _ hi) (a.subset _ hj))
  · rw [hBs, card_union_of_disjoint (hd _)]
    exact congrArg _ (card_sdiff_of_subset a.sub)

#print axioms Trial.trade
end EFXNPlusFive.FreeHole
