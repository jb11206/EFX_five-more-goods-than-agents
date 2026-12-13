import EFXNPlusFive.FreeReserve

/-! An old exterior and an unchanged inner assignment supply the
actual alternative price map, even when all exterior owners change. -/
namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [Fintype G] {X : Finset I}
    {T S Q C D J : Finset G} {p t r : I} {V R A : I → Finset G} {g : G} {v : I → G → ℝ}

structure Partition (C S T : Finset G) : Prop where
  union : S ∪ T = univ \ C
  sep : Disjoint S T

theorem Partition.left (a : Partition C S T) (hg : g ∈ S) : g ∉ C :=
  (mem_sdiff.mp (a.union ▸ (show g ∈ S ∪ T from mem_union_left _ hg))).2

theorem Partition.right (a : Partition C S T) (hg : g ∈ T) : g ∉ C :=
  (mem_sdiff.mp (a.union ▸ (show g ∈ S ∪ T from mem_union_right _ hg))).2

theorem Partition.separate (a : Partition C S T) (hQ : Q ⊆ C) (hD : D ⊆ C)
    (h : Disjoint Q D) : Disjoint (T ∪ Q) (S ∪ D) := by
  apply disjoint_left.mpr
  intro g hg hg'
  rcases mem_union.mp hg with ht | hq <;> rcases mem_union.mp hg' with hs | hd
  · exact disjoint_left.mp a.sep hs ht
  · exact a.right ht (hD hd)
  · exact a.left hs (hQ hq)
  exact disjoint_left.mp h hq hd

variable [Fintype I] [DecidableEq I]

theorem Rack.switch (x : Rack X T Q t p V) (u : Partition C S T) (l : Freight X S D R)
    (hv : ∀ i g, 0 ≤ v i g)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hD : D.card = 2 ∧ D ⊆ C) (hd : Disjoint Q D)
    (outside : ∀ g ∉ C, ∃ i, g ∈ A i)
    (slots : ∀ j, j ≠ r → ((A j).card ≤ 3 ∧ A j ⊆ C) ∨ ∃ g ∉ C, A j = {g})
    (hr : A r ⊆ C) (hq : ∃ i, i ≠ r ∧ Q ⊆ A i) (hb : ∃ i, i ≠ r ∧ D ⊆ A i)
    (inner : ∀ i ∈ X.erase t, Covers v C (A r) i (V i))
    (outer : ∀ i ∉ X, Covers v C (A r) i (R i)) :
    Switch v C t r A := by
  let F := combine X t V R (∅ : Finset G)
  have huniq := (x.merge l.cover l.unique (u.separate hQ.2 hD.2 hd)
    (show Disjoint (∅ : Finset G) ((T ∪ Q) ∪ (S ∪ D)) by simp)).2
  obtain ⟨e,he,hE,hr'⟩ := l.owner
  have kind (i) (hi : i ≠ t) : F i = Q ∨ F i = D ∨ ∃ g ∉ C, F i = {g} := by
    by_cases hx : i ∈ X
    · have hm := mem_erase.mpr ⟨hi,hx⟩
      unfold F; rw [combine_in hm]
      by_cases hip : i = p
      · exact Or.inl (hip.symm ▸ x.pair)
      obtain ⟨g,hg,h⟩ := x.bare i hm hip
      exact Or.inr (Or.inr ⟨g,u.right hg,h⟩)
    unfold F; rw [combine_out x.hole hx]
    by_cases hie : i = e
    · exact Or.inr (Or.inl (hie.symm ▸ hE))
    obtain ⟨g,hg,h⟩ := hr' i hx hie
    exact Or.inr (Or.inr ⟨g,u.left hg,h⟩)
  apply Switch.of_packets (X := F) hv _ _ _ slots
  · intro i hi
    by_cases hx : i ∈ X
    · have hm := mem_erase.mpr ⟨hi,hx⟩
      unfold F; rw [combine_in hm]; exact inner _ hm
    unfold F; rw [combine_out x.hole hx]; exact outer _ hx
  · intro i hi
    rcases kind i hi with h | h | h
    · rw [h]; exact Or.inl ⟨hQ.1.ge,hQ.2⟩
    · rw [h]; exact Or.inl ⟨hD.1.ge,hD.2⟩
    exact Or.inr h
  · intro i _ j _ hn
    exact disjoint_left.mpr (fun _ hi hj => hn (huniq i j _ hi hj))
  · intro i hi
    rcases kind i hi with h | h | ⟨g,hg,h⟩
    · rw [h]; exact hq
    · rw [h]; exact hb
    obtain ⟨j,hj⟩ := outside _ hg
    exact ⟨j,fun e => hg (hr (e ▸ hj)),by rw [h]; exact singleton_subset_iff.mpr hj⟩

#print axioms Rack.switch
end EFXNPlusFive.FreeHole
