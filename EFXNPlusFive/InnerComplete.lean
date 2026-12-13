import EFXNPlusFive.InnerSolve

/-!
# Append the returned good to the unchanged bare source

The source label remains on its original, exterior row. Its new
head is paid either by the old source comparison or by the rejection
bound on the inside. The other deletion exposes the returned atom.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U : Finset G} {P Z : Finset I}
  {s t : I} {N : I → Finset G} {f : I → G} {p : G}
  [DecidableEq G] [DecidableEq I] [Fintype G]

theorem Inner.attach (a : Inner v C U s P Z N) (hv : ∀ i g, 0 ≤ v i g)
    (ht : t ∉ Z) (src : ∀ i, i ≠ s → value v i (N t) ≤ value v i (N i))
    (hp : p ∈ Z.biUnion N) (hpc : p ∈ C)
    (fill : Filled v C U Z ((Z.biUnion N).erase p)) :
    ∃ m : OwnerMap I G, IsEFX v m := by
  obtain ⟨A, ha, hac, hau⟩ := fill
  let X (i : I) := if hi : i ∈ Z then A ⟨i, hi⟩ else
    if i = t then insert p (N i) else N i
  have xin (i : ↥Z) : X i.1 = A i := by simp [X, i.2]
  have xt : X t = insert p (N t) := by simp [X, ht]
  have xout (i : I) (hi : i ∉ Z) : X i = if i = t then insert p (N i) else N i :=
    dite_eq_right hi
  have old (i : I) (hi : i ∉ Z) : N i ⊆ X i := by
    rw [xout _ hi]
    split
    · exact subset_insert _ _
    · exact Subset.rfl
  have outside (i : I) (hi : i ∉ Z) (x : G) (hx : x ∈ X i) :
      (i = t ∧ x = p) ∨ x ∈ N i := by
    rw [xout _ hi] at hx
    split at hx
    · rcases mem_insert.mp hx with hx | hx
      · exact Or.inl ⟨by assumption, hx⟩
      · exact Or.inr hx
    · exact Or.inr hx
  have fresh (i : I) (hi : i ∉ Z) (x : G) (hx : x ∈ N i) : x ∉ Z.biUnion N := by
    intro h
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp h
    exact hi ((a.unique _ _ _ hxj hx) ▸ hj)
  have cross (i j : I) (hi : i ∈ Z) (hj : j ∉ Z) (x : G)
      (hxi : x ∈ X i) (hxj : x ∈ X j) : False := by
    have he : X i = A ⟨i,hi⟩ := dite_eq_left hi
    rw [he] at hxi
    obtain ⟨hne, hm⟩ := mem_erase.mp ((hac _).2 ⟨_, hxi⟩)
    rcases outside j hj x hxj with h | h
    · exact hne h.2
    · exact fresh j hj _ h hm
  have hpay (i : I) : Covers v C U i (X i) := by
    by_cases hi : i ∈ Z
    · exact (show X i = A ⟨i, hi⟩ from dite_eq_left hi).symm ▸ (ha ⟨i,hi⟩).1
    have h := a.paid i (fun e => hi (e.symm ▸ a.here))
    have hle := value_mono_of_nonnegative v hv i (old i hi)
    exact ⟨fun g hg => (h.1 g hg).trans hle, fun g hg => (h.2 g hg).trans hle⟩
  have harrow (i : I) : value v i (N t) ≤ value v i (X i) := by
    by_cases hi : i ∈ Z
    · exact (a.reject i hi _ (hpay i) t ht).le
    exact (src i (fun e => hi (e.symm ▸ a.here))).trans
      (value_mono_of_nonnegative v hv _ (old i hi))
  apply exists_efx_of_bundles v X
  · intro g
    by_cases he : g = p
    · exact ⟨t, by rw [xt, he]; exact mem_insert_self _ _⟩
    obtain ⟨i, hi⟩ := a.cover g
    by_cases hin : i ∈ Z
    · obtain ⟨j, hj⟩ := (hac g).1 (mem_erase.mpr ⟨he, mem_biUnion.mpr ⟨i, hin, hi⟩⟩)
      exact ⟨j.1, by rwa [xin j]⟩
    exact ⟨i, old _ hin hi⟩
  · intro i j g hi hj
    by_cases hiz : i ∈ Z
    · by_cases hjz : j ∈ Z
      · have hxi : X i = A ⟨i,hiz⟩ := dite_eq_left hiz
        have hxj : X j = A ⟨j,hjz⟩ := dite_eq_left hjz
        rw [hxi] at hi
        rw [hxj] at hj
        exact congrArg Subtype.val (hau _ _ _ hi hj)
      · exact (cross i j hiz hjz _ hi hj).elim
    by_cases hjz : j ∈ Z
    · exact (cross j i hjz hiz _ hj hi).elim
    rcases outside i hiz g hi with ⟨hit, hgp⟩ | hni
    · rcases outside j hjz g hj with ⟨hjt, _⟩ | hnj
      · exact hit.trans hjt.symm
      · exact (fresh j hjz _ hnj (hgp.symm ▸ hp)).elim
    · rcases outside j hjz g hj with ⟨_, hgp⟩ | hnj
      · exact (fresh i hiz _ hni (hgp.symm ▸ hp)).elim
      · exact a.unique _ _ _ hni hnj
  · intro i j g hg
    by_cases hj : j ∈ Z
    · have hx : X j = A ⟨j, hj⟩ := dite_eq_left hj
      rw [hx] at hg ⊢
      exact (ha _).2 i _ (hpay i) _ hg
    have hjs : j ≠ s := fun e => hj (e.symm ▸ a.here)
    obtain ⟨x, hx, hjx⟩ := a.bare j hjs (fun hm => hj (a.held hm))
    by_cases hjt : j = t
    · subst j
      have hpx : p ≠ x := fun e => hx (e ▸ hpc)
      have hlt := harrow i
      rw [hjx] at hlt
      rw [xt, hjx] at hg ⊢
      rcases mem_insert.mp hg with h | h
      · subst g
        rwa [erase_insert (show p ∉ ({x} : Finset G) from fun h => hpx (mem_singleton.mp h))]
      · have hgx := mem_singleton.mp h
        have he : ({p,x} : Finset G).erase x = {p} := by rw [erase_insert_of_ne hpx, erase_singleton]; rfl
        simpa [hgx, he, value] using (hpay i).1 p hpc
    · have he : X j = {x} := by rw [xout j hj, ite_eq_right hjt, hjx]
      rw [he, mem_singleton] at hg
      rw [he, hg, erase_singleton]
      simpa [value] using value_nonnegative v hv i (X i)

theorem Inner.complete (a : Inner v C U s P Z N) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (htop : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (rank : ∀ Y ⊆ Z, s ∈ Y → ShutInner v C U s N Y →
      Y.card ≤ (Y.biUnion (eligible v C)).card + 2 ∧ MatchOn (withTop (eligible v C) f) Y)
    (ht : t ∉ Z) (src : ∀ i, i ≠ s → value v i (N t) ≤ value v i (N i)) :
    ∃ m : OwnerMap I G, IsEFX v m := by
  obtain ⟨p, hp, hpc, fill⟩ := a.solve hv hf htop rank
  exact a.attach hv ht src hp hpc fill

#print axioms Inner.complete
end EFXNPlusFive.FreeHole
