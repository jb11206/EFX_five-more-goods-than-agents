import EFXNPlusFive.PaidSource

/-! A bare source in either paid-three shape completes or yields the actual
paid-four arrangement. The newly exposed singleton is counted as a ninth
physical label, even if some price is zero. -/
namespace EFXNPlusFive
open Finset

variable {I G : Type*}

structure PaidThree (v : I → G → ℝ) (C : Finset G) (P : Finset I) (B : I → Finset G)
    : Prop where
  three : P.card = 3
  active : ∀ i ∈ P, 2 ≤ (B i).card ∧ B i ⊆ C
  bare : ∀ i ∉ P, ∃ q, q ∉ C ∧ B i = {q}
  outside : ∀ q ∉ C, ∃ i, q ∈ B i
  unique : ∀ i j q, q ∈ B i → q ∈ B j → i = j
  paid : ∀ i q, q ∈ C → v i q ≤ value v i (B i)
  efx [DecidableEq G] : LiteralEFX v B

namespace PaidThree
variable [Fintype G] [DecidableEq G] {v : I → G → ℝ} {C : Finset G}
    {P : Finset I} {B : I → Finset G} (u : PaidThree v C P B)

include u

theorem bare_exit_of_one_spare (hv : ∀ i g, 0 ≤ v i g)
    {x : G} (hx : x ∈ C) (hfree : ∀ i, x ∉ B i)
    (hc : ∀ g, g ≠ x → ∃ i, g ∈ B i)
    {s : I} (hs : s ∉ P) (hsrc : ∀ i, value v i (B s) ≤ value v i (B i)) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  obtain ⟨q,_,hb⟩ := u.bare s hs
  exact complete_bare_source hv u.efx u.unique hfree hc (fun i => u.paid i x hx) hb hsrc

omit [Fintype G] in
/-- Appending one free active atom to a paid bare source in the 222 shape
produces four actual paid pairs on the expanded active set. -/
theorem bare_exit_of_three_pairs [DecidableEq I] (hv : ∀ i g, 0 ≤ v i g)
    (hpairs : ∀ i ∈ P, (B i).card = 2)
    {x : G} (hx : x ∈ C) (hfree : ∀ i, x ∉ B i)
    {s : I} (hs : s ∉ P) (hsrc : ∀ i, value v i (B s) ≤ value v i (B i)) :
    ∃ q ∉ C, ∃ A, PaidFour v (insert q C) (insert s P) A := by
  classical
  obtain ⟨q,hqc,hbs⟩ := u.bare s hs
  let A (i : I) := if i = s then insert x (B i) else B i
  have has : A s = insert x (B s) := ite_eq_left rfl
  have hao (i : I) (hi : i ≠ s) : A i = B i := ite_eq_right hi
  have hmon (i : I) : B i ⊆ A i := by
    by_cases hi : i = s
    · subst i
      rw [has]
      exact subset_insert _ _
    · rw [hao i hi]
  have hold (i : I) (g : G) (hne : g ≠ x) (hi : g ∈ A i) : g ∈ B i := by
    by_cases his : i = s
    · subst i
      rw [has, mem_insert] at hi
      exact hi.resolve_left hne
    · rwa [hao i his] at hi
  have hxhere (i : I) (hi : x ∈ A i) : i = s := by
    by_contra hn
    exact hfree i (hao i hn ▸ hi)
  have hqmem : q ∈ B s := by rw [hbs]; exact mem_singleton_self _
  have hgain (i : I) : value v i (B i) ≤ value v i (A i) :=
    sum_le_sum_of_subset_of_nonneg (hmon i) (fun g _ _ => hv i g)
  refine ⟨q,hqc,A,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [card_insert_of_notMem hs,u.three]
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · refine ⟨?_,?_⟩
      · rw [has,card_insert_of_notMem (hfree _),hbs,card_singleton]
      · rw [has,hbs]
        intro g hg
        rcases mem_insert.mp hg with rfl | h
        · exact mem_insert_of_mem hx
        · exact (mem_singleton.mp h).symm ▸ mem_insert_self _ _
    · have his : i ≠ s := fun h => hs (h ▸ hi)
      rw [hao _ his]
      exact ⟨hpairs _ hi,(u.active _ hi).2.trans (subset_insert _ _)⟩
  · intro i hi
    have his : i ≠ s := fun eq => hi (eq.symm ▸ mem_insert_self _ _)
    have hip : i ∉ P := fun hk => hi (mem_insert_of_mem hk)
    obtain ⟨r,hr,hbr⟩ := u.bare i hip
    have hrne : r ≠ q := by
      intro he
      have hei := u.unique i s r (by rw [hbr]; exact mem_singleton_self _) (he.symm ▸ hqmem)
      exact his hei
    exact ⟨r,fun hm => (mem_insert.mp hm).elim hrne hr,by rwa [hao i his]⟩
  · intro g hg
    obtain ⟨i,hi⟩ := u.outside g (fun hm => hg (mem_insert_of_mem hm))
    exact ⟨i,hmon i hi⟩
  · intro i j g hi hj
    by_cases he : g = x
    · subst g
      exact (hxhere i hi).trans (hxhere j hj).symm
    · exact u.unique i j g (hold i g he hi) (hold j g he hj)
  · intro i g hg
    apply le_trans _ (hgain i)
    rcases mem_insert.mp hg with rfl | h
    · simpa [hbs,value] using hsrc i
    · exact u.paid i g h

#print axioms bare_exit_of_one_spare
#print axioms bare_exit_of_three_pairs
end PaidThree
end EFXNPlusFive
