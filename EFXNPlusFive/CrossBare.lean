import EFXNPlusFive.CrossDrop

/-!
# Bare-source path exclusions

Use an intact old path from a bare source to the persistent triple, or
a pair charged on that path together with a disjoint path installing
the triple. The latter path may pass through the other old pair.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J K : Finset G} {P E Z : Finset I}
  {s t r e p q i j k u : I} {N W B X : I → Finset G} {f : I → G} {d : G}
  [DecidableEq G] [DecidableEq I] [Fintype I]

omit [DecidableEq G] [DecidableEq I] [Fintype I] in
theorem end_ne (path : Walk (edge v s N) k i) (hks : k ≠ s) : i ≠ s := by
  rcases path.cases_tail with h | ⟨_, _, h⟩
  · exact h ▸ hks
  · exact h.2.1

omit [DecidableEq G] [DecidableEq I] [Fintype I] in
theorem old_price (src : ∀ j, ¬ edge v s N j k) (hk : k ≠ s)
    (i : I) (hi : i ≠ s) : value v i (N k) ≤ value v i (N i) :=
  le_of_not_gt (fun h => src i ⟨hi, hk, h⟩)

theorem QuietFor.no_bare_U (quiet : QuietFor v C s (some U))
    (n : Chosen v C W s P N)
    (hv : ∀ i g, 0 ≤ v i g) (hN : ∀ i, i ≠ s → Covers v C U i (N i))
    (hU : U ⊆ N s) (hc : U.card = 3) (hks : k ≠ s) (hkp : k ∉ P)
    (src : ∀ j, ¬ edge v s N j k) (path : Walk (edge v s N) k i)
    (gain : value v i (N i) < value v i U) : False := by
  obtain ⟨σ, hσ⟩ := route n.clear path
  have his := end_ne path hks
  have hs : σ s = s := (hσ.loose s (Ne.symm his)).resolve_right (fun h => h.1 rfl)
  let X (j : I) := if j = k then U else N j
  have xk : X k = U := ite_eq_left rfl
  have xo (j : I) (hj : j ≠ k) : X j = N j := ite_eq_right hj
  have hg (j : I) (_ : j ≠ s) : value v j (N j) ≤ value v j (X (σ j)) := by
    by_cases hji : j = i
    · subst j; rw [hσ.endslot, xk]; exact gain.le
    rw [xo _ (fun h => hji (σ.injective (h.trans hσ.endslot.symm)))]
    rcases hσ.loose _ hji with h | h
    · rw [h]
    · exact h.2.2.le
  apply quiet.drop n.toInventory hv hN (hU.trans n.quartet.2) hc hks hkp
    (mem_insert_self _ _) xk _ _ _ σ hs hg
  · exact fun j hj => (old_price src hks j hj).trans (hg j hj)
  · intro j hj hjk
    rw [xo _ hjk]
    exact n.pair _ ((mem_insert.mp hj).resolve_left hjk)
  · rw [coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨?_, ?_⟩
    · intro j hj l hl hjl
      change Disjoint (X j) (X l)
      rw [xo j (fun h => hkp (h ▸ hj)), xo l (fun h => hkp (h ▸ hl))]
      exact n.active.disjoint P hj hl hjl
    · intro j hj hkj
      rw [xk, xo _ (Ne.symm hkj)]
      exact disjoint_left.mpr fun _ hu hm => n.hole ((n.unique _ _ _ hm (hU hu)) ▸ hj)
  · exact fun j _ hj => xo _ (fun h => hj (h.symm ▸ mem_insert_self _ _))

theorem QuietFor.no_two_paths (quiet : QuietFor v C s (some U))
    (n : Chosen v C W s P N)
    (hv : ∀ i g, 0 ≤ v i g) (hN : ∀ i, i ≠ s → Covers v C U i (N i))
    (hU : U ⊆ N s) (hc : U.card = 3)
    (hq : q ∈ P) (hks : k ≠ s) (hkp : k ∉ P)
    (src : ∀ j, ¬ edge v s N j k) (path : Walk (edge v s N) k i)
    (toU : Walk (edge v s N) q r) (sep : ¬ Walk (edge v s N) q i)
    (gainU : value v r (N r) ≤ value v r U)
    (hJ : J ⊆ C \ U) (hJ2 : J.card = 2)
    (hother : ∀ j ∈ P, j ≠ q → Disjoint J (N j))
    (gainJ : value v i (N i) ≤ value v i J) : False := by
  obtain ⟨σ, hσi, hσr, hσ⟩ := join_routes n.clear path toU sep
  have hqs : q ≠ s := fun h => n.hole (h ▸ hq)
  have his := end_ne path hks
  have hrs := end_ne toU hqs
  have hs : σ s = s := (hσ s (Ne.symm his) (Ne.symm hrs)).resolve_right (fun h => h.1 rfl)
  have hkq : k ≠ q := fun he => hkp (he.symm ▸ hq)
  let X (j : I) := if j = k then J else if j = q then U else N j
  have xk : X k = J := ite_eq_left rfl
  have xq : X q = U := by simp [X, Ne.symm hkq]
  have xo (j : I) (hjk : j ≠ k) (hjq : j ≠ q) : X j = N j := by simp [X, hjk, hjq]
  have nk (j : I) (hj : j ∈ P) : j ≠ k := fun he => hkp (he ▸ hj)
  have hg (j : I) (_ : j ≠ s) : value v j (N j) ≤ value v j (X (σ j)) := by
    by_cases hji : j = i
    · subst j; rw [hσi, xk]; exact gainJ
    by_cases hjr : j = r
    · subst j; rw [hσr, xq]; exact gainU
    rw [xo _ (fun h => hji (σ.injective (h.trans hσi.symm)))
      (fun h => hjr (σ.injective (h.trans hσr.symm)))]
    rcases hσ _ hji hjr with h | h
    · rw [h]
    · exact h.2.2.le
  have sepU (j : I) (hj : j ∈ P) : Disjoint U (N j) :=
    disjoint_left.mpr fun _ hu hm => n.hole ((n.unique _ _ _ hm (hU hu)) ▸ hj)
  apply quiet.drop n.toInventory hv hN (hU.trans n.quartet.2) hc hks hkp
    (mem_insert_of_mem hq) xq _ _ _ σ hs hg
  · exact fun j hj => (old_price src hks j hj).trans (hg j hj)
  · intro j hj hjq
    by_cases hjk : j = k
    · subst j; rw [xk]; exact ⟨hJ2, hJ.trans sdiff_subset⟩
    rw [xo _ hjk hjq]
    exact n.pair _ ((mem_insert.mp hj).resolve_left hjk)
  · rw [coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨?_, ?_⟩
    · intro j hj l hl hjl
      change Disjoint (X j) (X l)
      by_cases hjq : j = q
      · subst j; rw [xq, xo _ (nk l hl) (Ne.symm hjl)]
        exact sepU l hl
      rw [xo _ (nk j hj) hjq]
      by_cases hlq : l = q
      · subst l; rw [xq]; exact (sepU j hj).symm
      rw [xo _ (nk l hl) hlq]
      exact n.active.disjoint P hj hl hjl
    · intro j hj hkj
      rw [xk]
      by_cases hjq : j = q
      · subst j; rw [xq]; exact (subset_sdiff.mp hJ).2
      rw [xo _ (Ne.symm hkj) hjq]; exact hother _ hj hjq
  · exact fun j _ hj => xo _ (fun h => hj (h.symm ▸ mem_insert_self _ _))
      (fun h => hj (h.symm ▸ mem_insert_of_mem hq))

#print axioms QuietFor.no_bare_U
#print axioms QuietFor.no_two_paths
end EFXNPlusFive.FreeHole
