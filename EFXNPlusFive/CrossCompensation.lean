import EFXNPlusFive.CrossBare

/-!
# Giving the old right pair plus the spare to the vacancy

If all occupied prices already pay every head and a right-cone path
can install U, a sufficiently valuable right triple at the vacancy
completes. The check uses the final receipts, not the possibly too
cheap *unpadded* right pair at that row.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J K : Finset G} {P E Z : Finset I}
  {s t r e p q i j k u : I} {N W B X : I → Finset G} {f : I → G} {d : G}
  [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]

omit [Fintype I] in
theorem append_permuted (uniq : ∀ i j g, g ∈ X i → g ∈ X j → i = j)
    (free : ∀ i, d ∉ X i) (cover : ∀ g, g ≠ d → ∃ i, g ∈ X i)
    (efx : LiteralEFX v X) (σ : Equiv.Perm I)
    (gain : ∀ i, value v i (X i) ≤ value v i (if σ i = q then insert d (X q) else X (σ i)))
    (heads : ∀ i, ∀ g ∈ insert d (X q), value v i ((insert d (X q)).erase g) ≤
      value v i (if σ i = q then insert d (X q) else X (σ i))) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  let A (i : I) := if i = q then insert d (X q) else X i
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
  apply exists_efx_of_bundles v (fun i => A (σ i))
  · intro g
    by_cases hg : g = d
    · exact ⟨σ.symm q, by simp [aq, hg]⟩
    obtain ⟨i, hi⟩ := cover g hg
    exact ⟨σ.symm i, by simpa using sub _ hi⟩
  · intro i j g hi hj
    apply σ.injective
    by_cases hg : g = d
    · subst g; exact (who _ hi).trans (who _ hj).symm
    exact uniq _ _ _ (other _ g hg hi) (other _ g hg hj)
  · intro i j g hg
    change g ∈ A (σ j) at hg
    change value v i ((A (σ j)).erase g) ≤ value v i (A (σ i))
    by_cases hj : σ j = q
    · rw [hj, aq] at hg ⊢; exact heads _ _ hg
    rw [ao _ hj] at hg ⊢
    exact (efx i _ _ hg).trans (gain i)

theorem Cross.compensate (a : Cross v C s N U r E B Z e)
    (n : Chosen v C W s P N) (hv : ∀ i g, 0 ≤ v i g)
    (hf : Floor v C s N) (hu : Covers v C U s U)
    (hd : N s = insert d U) (hdu : d ∉ U) (hq : q ∈ P)
    (path : Walk (edge v s N) q i)
    (goal : value v i (N i) ≤ value v i U)
    (stock : value v s U ≤ value v s (insert d (N q)))
    (heads : ∀ j, j ≠ s → ∀ g ∈ insert d (N q),
      value v j ((insert d (N q)).erase g) ≤ value v j (N j)) :
    ∃ m : OwnerMap I G, IsEFX v m := by
  obtain ⟨X, free, cover⟩ := a.placement hv hf n.toInventory hu hd hdu
  obtain ⟨σ, hσ⟩ := route n.clear path
  have hqs : q ≠ s := fun h => n.hole (h ▸ hq)
  have his := end_ne path hqs
  have hs : σ s = s := (hσ.loose s (Ne.symm his)).resolve_right (fun h => h.1 rfl)
  let τ := σ.trans (Equiv.swap s q)
  have ts : τ s = q := by simp [τ, hs]
  have ti : τ i = s := by simp [τ, hσ.endslot]
  let Y (j : I) := if τ j = q then insert d (offer s N U q) else offer s N U (τ j)
  have ys : Y s = insert d (N q) := by simp [Y, ts, offer_off _ hqs]
  have off (j : I) (hjs : j ≠ s) : value v j (N j) ≤ value v j (Y j) := by
    have hn : τ j ≠ q := fun h => hjs (τ.injective (h.trans ts.symm))
    unfold Y
    rw [ite_eq_right hn]
    by_cases hji : j = i
    · subst j; rw [ti, offer_here]; exact goal
    have h₁ : σ j ≠ s := fun h => hjs (σ.injective (h.trans hs.symm))
    have h₂ : σ j ≠ q := fun h => hji (σ.injective (h.trans hσ.endslot.symm))
    have ht : τ j = σ j := Equiv.swap_apply_of_ne_of_ne h₁ h₂
    rw [ht, offer_off _ h₁]
    rcases hσ.loose _ hji with h | h
    · rw [h]
    · exact h.2.2.le
  apply append_permuted (q := q) X.unique free cover X.efx τ
  · intro j
    change value v j (offer s N U j) ≤ value v j (Y j)
    by_cases hjs : j = s
    · subst j; rw [offer_here, ys]; exact stock
    rw [offer_off _ hjs]; exact off _ hjs
  · intro j g hg
    change value v j ((insert d (offer s N U q)).erase g) ≤ value v j (Y j)
    rw [offer_off _ hqs] at hg ⊢
    by_cases hjs : j = s
    · subst j; rw [ys]; exact value_mono_of_nonnegative v hv s (erase_subset _ _)
    exact (heads _ hjs _ hg).trans (off _ hjs)

#print axioms Cross.compensate
end EFXNPlusFive.FreeHole
