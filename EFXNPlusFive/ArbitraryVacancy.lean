import EFXNPlusFive.PaidSource
import EFXNPlusFive.PairSelection

/-!
# Releasing an original pair at any requested vacancy

The released pair need not initially belong to the requested row. Give
that row all paired *indices* as neighbours. Every other row may take
any original packet at least as good as its own. A Hall violation isolates
a nonempty exterior of singleton holders, which completes directly.
-/

namespace EFXNPlusFive.PaidFour
open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P : Finset I} {W : I → Finset G}
  (h : PaidFour v C P W)

include h

/-- A permutation assigns a real, originally paid pair to the vacancy
and weakly improves all other rows. The vacancy itself has no floor. -/
theorem release_perm (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) (s : I) :
    ∃ σ : Equiv.Perm I, σ s ∈ P ∧
      ∀ i, i ≠ s → value v i (W i) ≤ value v i (W (σ i)) := by
  classical
  let N (i : I) := if i = s then P
    else univ.filter (fun j => value v i (W i) ≤ value v i (W j))
  have hN (i j : I) (hi : i ≠ s) :
      j ∈ N i ↔ value v i (W i) ≤ value v i (W j) := by simp [N, hi]
  rcases Matching.matchOn_or_violation N univ with ⟨f, hfi, hfe⟩ | ⟨D, _, hd⟩
  · let g (i : I) := f ⟨i, mem_univ _⟩
    have hinj : Function.Injective g := by
      intro i j hij
      exact congrArg Subtype.val (hfi hij)
    let σ : Equiv.Perm I := Equiv.ofBijective g ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hσ (i : I) : σ i ∈ N i := hfe ⟨i, mem_univ _⟩
    exact ⟨σ, by simpa [N] using hσ s, fun i hi => (hN i _ hi).mp (hσ i)⟩
  · have self (i : I) (hi : i ∈ D) (hne : i ≠ s) : i ∈ D.biUnion N :=
      mem_biUnion.mpr ⟨i, hi, (hN i i hne).2 le_rfl⟩
    have hs : s ∈ D := by
      by_contra hn
      exact hd.not_ge (card_le_card (show D ⊆ D.biUnion N from
        fun i hi => self i hi (fun he => hn (he ▸ hi))))
    have hu : D.erase s = D.biUnion N := by
      apply eq_of_subset_of_card_le
      · intro i hi
        exact self i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      · have := card_erase_add_one hs
        omega
    have hp : P ⊆ D.erase s := by
      rw [hu]
      exact fun j hj => mem_biUnion.mpr ⟨s, hs, by simpa [N] using hj⟩
    exfalso
    apply no
    apply h.exterior_exit hv hex (D.erase s)ᶜ
      ⟨s, mem_compl.mpr (notMem_erase _ _)⟩
      (fun j hj hjp => mem_compl.mp hj (hp hjp))
    intro i hi j hj
    have hin : i ∈ D.erase s := by simpa using hi
    obtain ⟨hne, hiD⟩ := mem_erase.mp hin
    apply le_of_not_gt
    intro hgt
    apply mem_compl.mp hj
    rw [hu]
    exact mem_biUnion.mpr ⟨i, hiD, (hN i j hne).mpr hgt.le⟩

/-- Repack only the vacancy. All other rows receive intact original
packets at the chosen indices, without changing the observer in a price test. -/
theorem start_perm (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    {s : I} (σ : Equiv.Perm I) (hp : σ s ∈ P)
    (hgain : ∀ i, i ≠ s → value v i (W i) ≤ value v i (W (σ i))) :
    ∃ A, PairSelection.Candidate v C W s A := by
  classical
  obtain ⟨T, hc, ht, hu, hsub, hpair, hprice⟩ := h.release hex hp
  let A (j : I) := if j = s then T else W (σ j)
  have has : A s = T := ite_eq_left rfl
  have hao (j : I) (hj : j ≠ s) : A j = W (σ j) := ite_eq_right hj
  have hdis (i : I) (hi : i ≠ s) (x : G) (hx : x ∈ T) : x ∉ A i := by
    rw [hao i hi]
    exact (hu x).1 hx (σ i) (fun he => hi (σ.injective he))
  refine ⟨A, ?_, ?_, ?_, Or.inl (by rw [has]; exact ⟨hc, ht⟩), ?_, ?_, ?_⟩
  · intro g
    by_cases hg : g ∈ T
    · exact ⟨s, by rwa [has]⟩
    by_contra hn
    apply hg
    apply (hu g).2
    intro k hk hkg
    have hne : σ.symm k ≠ s := by
      intro he
      apply hk
      rw [← he, σ.apply_symm_apply]
    exact hn ⟨σ.symm k, by rwa [hao _ hne, σ.apply_symm_apply]⟩
  · intro i j g hi hj
    by_cases his : i = s
    · subst i
      rw [has] at hi
      exact by_contra (fun hn => hdis j (Ne.symm hn) _ hi hj)
    by_cases hjs : j = s
    · subst j
      rw [has] at hj
      exact (hdis i his _ hj hi).elim
    rw [hao i his] at hi
    rw [hao j hjs] at hj
    exact σ.injective (h.unique _ _ g hi hj)
  · intro i hi
    rw [hao i hi]
    by_cases hk : σ i ∈ P
    · exact Or.inl (h.pair _ hk)
    · exact Or.inr (h.bare _ hk)
  · intro i hi
    rw [hao i hi]
    exact hgain i hi
  · refine ⟨σ s, ?_⟩
    intro g hg
    rw [has]
    exact (hprice g hg).trans (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hv (σ s) q))
  · exact fun _ => ⟨σ s, W (σ s), by rwa [has], hpair, hprice⟩

/-- The vacant menu construction works separately for every specified row,
with a genuine paid pair inside any missing triple. -/
theorem select_menu_any (hv : ∀ i g, 0 ≤ v i g)
    (hex : Fintype.card G = Fintype.card I + 5)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) (s : I) :
    ∃ A, VacantMenu v C s A ∧ (∀ i, i ≠ s → value v i (W i) ≤ value v i (A i)) ∧
      ((A s).card = 3 → ∃ i Q, Q ⊆ A s ∧ Q.card = 2 ∧ ∀ g ∈ C, v i g ≤ value v i Q) := by
  obtain ⟨σ, hp, hgain⟩ := h.release_perm hv hex no s
  exact PairSelection.maximise hv h.paid (h.start_perm hv hex σ hp hgain)

#print axioms release_perm
#print axioms start_perm
#print axioms select_menu_any
end EFXNPlusFive.PaidFour
