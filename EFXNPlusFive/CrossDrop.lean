import EFXNPlusFive.CrossOpposite

/-!
# Installing three active seats by dropping a bare label

A physical permutation installs one triple and two disjoint pairs on
the occupied rows. If it pays the former pure label as well, this is
the forbidden optional-singleton configuration. No changed head is
tested against a fictitious earlier price.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J K : Finset G} {P E Z : Finset I}
  {s t r e p q i j k u : I} {N W B X : I → Finset G} {f : I → G} {d : G}
  [DecidableEq G] [DecidableEq I] [Fintype I]

omit [Fintype I] in
theorem QuietFor.drop (quiet : QuietFor v C s (some U)) (n : Inventory C s P N)
    (hv : ∀ i g, 0 ≤ v i g) (hN : ∀ i, i ≠ s → Covers v C U i (N i))
    (hU : U ⊆ C) (hc : U.card = 3)
    (hks : k ≠ s) (hkp : k ∉ P) (hu : u ∈ insert k P)
    (hx : X u = U) (hp : ∀ i ∈ insert k P, i ≠ u → (X i).card = 2 ∧ X i ⊆ C)
    (hd : (↑(insert k P) : Set I).PairwiseDisjoint X)
    (same : ∀ i, i ≠ s → i ∉ insert k P → X i = N i)
    (σ : Equiv.Perm I) (hs : σ s = s)
    (gain : ∀ i, i ≠ s → value v i (N i) ≤ value v i (X (σ i)))
    (paid : ∀ i, i ≠ s → value v i (N k) ≤ value v i (X (σ i))) : False := by
  let R := insert k P
  have hsr : s ∉ R := fun h => (mem_insert.mp h).elim (Ne.symm hks) n.hole
  let A (i : I) := if i = s then N k else X i
  have hAs : A s = N k := ite_eq_left rfl
  have hao (i : I) (hi : i ≠ s) : A i = X i := ite_eq_right hi
  have har (i : I) (hi : i ∈ R) : A i = X i :=
    hao _ (fun he => hsr (he ▸ hi))
  have huA : A u = U := (har _ hu).trans hx
  have hpair (i : I) (hi : i ∈ R) (hiu : i ≠ u) : (A i).card = 2 ∧ A i ⊆ C := by
    rw [har _ hi]
    exact hp _ hi hiu
  have inside (i : I) (hi : i ∈ R) : 2 ≤ (A i).card ∧ A i ⊆ C := by
    by_cases hiu : i = u
    · subst i; rw [huA, hc]; exact ⟨by decide, hU⟩
    exact ⟨(hpair _ hi hiu).1.ge, (hpair _ hi hiu).2⟩
  have bare (i : I) (hi : i ∉ R) : ∃ x, x ∉ C ∧ A i = {x} := by
    by_cases his : i = s
    · subst i; rw [hAs]; exact n.bare k hks hkp
    rw [hao _ his, same i his hi]
    exact n.bare i his (fun h => hi (mem_insert_of_mem h))
  have outside (x : G) (hxc : x ∉ C) : ∃ i, x ∈ A i := by
    obtain ⟨i, hi⟩ := n.cover x
    by_cases hik : i = k
    · subst i; exact ⟨s, by rwa [hAs]⟩
    have his : i ≠ s := fun h => hxc (n.quartet.2 (h ▸ hi))
    have hir : i ∉ R := fun h => (mem_insert.mp h).elim hik
      (fun hm => hxc ((n.pair _ hm).2 hi))
    exact ⟨i, by rwa [hao i his, same i his hir]⟩
  have onR (i : I) (x : G) (hi : x ∈ A i) (hxc : x ∈ C) : i ∈ R := by
    by_contra hn
    obtain ⟨g, hg, he⟩ := bare i hn
    rw [he, mem_singleton] at hi
    exact hg (hi ▸ hxc)
  have offR (i : I) (x : G) (hi : x ∈ A i) (hxc : x ∉ C) :
      x ∈ N (Equiv.swap s k i) := by
    have hir : i ∉ R := fun h => hxc ((inside _ h).2 hi)
    by_cases his : i = s
    · subst i; rw [Equiv.swap_apply_left]; rwa [hAs] at hi
    have hik : i ≠ k := fun h => hir (h.symm ▸ mem_insert_self _ _)
    rw [Equiv.swap_apply_of_ne_of_ne his hik]
    rwa [hao _ his, same _ his hir] at hi
  have uniq (i j : I) (x : G) (hi : x ∈ A i) (hj : x ∈ A j) : i = j := by
    by_cases hxc : x ∈ C
    · have hir := onR i x hi hxc
      have hjr := onR j x hj hxc
      rw [har _ hir] at hi
      rw [har _ hjr] at hj
      exact by_contra (fun hn => disjoint_left.mp (hd hir hjr hn) hi hj)
    exact (Equiv.swap s k).injective (n.unique _ _ _ (offR i x hi hxc) (offR j x hj hxc))
  obtain ⟨g, hg, hgk⟩ := n.bare k hks hkp
  have off (i : I) (hi : i ≠ s) : A (σ i) = X (σ i) :=
    hao _ (fun he => hi (σ.injective (he.trans hs.symm)))
  have cover (i : I) (hi : i ≠ s) : Covers v C U i (A (σ i)) := by
    have hle : value v i (N i) ≤ value v i (A (σ i)) := by rw [off i hi]; exact gain i hi
    exact ⟨fun x h => ((hN _ hi).1 x h).trans hle,
      fun x h => ((hN _ hi).2 x h).trans hle⟩
  have hm (i : I) := mapped_mem σ R i
  apply quiet (k := g) (P := R.map σ.symm.toEmbedding) (B := fun i => A (σ i))
  · refine ⟨by unfold R; rw [card_map, card_insert_of_notMem hkp, n.two],
      by rw [hm, hs]; exact hsr, hg, by rw [hs, hAs, hgk],
      fun i hi => inside _ ((hm i).1 hi), fun i hi => bare _ (fun h => hi ((hm i).2 h)),
      ?_, fun _ _ _ h₁ h₂ => σ.injective (uniq _ _ _ h₁ h₂), ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := outside x hx
      exact ⟨σ.symm i, by simpa using hi⟩
    · intro i hi
      refine ⟨⟨(cover i hi).1, ?_⟩, ?_⟩
      · rw [off i hi]; simpa [hgk, value] using paid i hi
      intro j x hx
      change x ∈ A (σ j) at hx
      change value v i ((A (σ j)).erase x) ≤ value v i (A (σ i))
      by_cases hju : σ j = u
      · rw [hju, huA] at hx ⊢
        exact (cover i hi).2 _ hx
      by_cases hj : σ j ∈ R
      · have h1 : ((A (σ j)).erase x).card = 1 := by
          rw [card_erase_of_mem hx, (hpair _ hj hju).1]
        obtain ⟨y, hy⟩ := card_eq_one.mp h1
        have hmem : y ∈ A (σ j) := mem_of_mem_erase (by rw [hy]; exact mem_singleton_self _)
        simpa [hy, value] using (cover i hi).1 y ((inside _ hj).2 hmem)
      obtain ⟨y, _, hy⟩ := bare _ hj
      rw [hy, mem_singleton] at hx
      rw [hy, hx, erase_singleton]
      simpa [value] using value_nonnegative v hv i (A (σ i))
  · exact Shape.move (T := some U) ⟨u, hu, huA, hc, fun j hj hju => (hpair j hj hju).1⟩ σ

#print axioms QuietFor.drop
end EFXNPlusFive.FreeHole
