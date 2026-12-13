import EFXNPlusFive.CrossCourt

/-!
# The first crossed price inequalities

A seat in either arm can be reserved together with an actual best
U-head at another row. The same two-hole test with the terminal
exterior buys every Y head, then the whole Y, strictly below the
shifted exterior reserve throughout X.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t h : I} {R A : I → Finset G} {k z g u : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]


structure Arm (v : I → G → ℝ) (C U : Finset G) (X : Finset I) (i : I)
    (Q : Finset G) : Prop where
  place : i ∈ X
  pair : Q.card = 2 ∧ Q ⊆ C
  apart : Disjoint Q U
  charge : Covers v C U i Q

omit [DecidableEq I] in
theorem Court.peak (a : Court v C U S T X D Y R z k) (hi : i ∈ X) :
    ∃ Q, (Q.card = 2 ∧ Q ⊆ C) ∧ Q ⊆ U ∧ Clears v C S i Q := by
  obtain ⟨g, hg, hc⟩ := a.attain i hi
  exact ⟨U.erase g, ⟨by rw [card_erase_of_mem hg, a.retained.1],
    (erase_subset _ _).trans a.retained.2⟩, erase_subset _ _, a.charge _ hi _ hc⟩

theorem Court.partner (a : Court v C U S T X D Y R z k) (hi : i ∈ X) :
    ∃ j ∈ X, ¬ Parallel (jGraph v C S T) X i j := by
  obtain ⟨j, hj, hs⟩ := a.expose_j hi
  exact ⟨j, mem_of_mem_erase hj, not_parallel_of_seats hs.matchOn⟩

theorem Court.pool_pair (a : Court v C U S T X D Y R z k)
    (hi : i ∈ X) (hk : K ⊆ Y) (hc : K.card = 2) : Below v C z i K := by
  obtain ⟨j, hj, sep⟩ := a.partner hi
  obtain ⟨Q, hQ, hqu, hq⟩ := a.peak hj
  exact a.pair_X hQ ⟨hc, hk.trans a.pool.2⟩ (a.sep.mono_left hqu)
    (a.arms.symm.mono_left hk) (a.sepY.symm.mono hk hqu) hi hj sep (hq.at a.cost)

theorem Court.pool_heads (a : Court v C U S T X D Y R z k)
    (hi : i ∈ X) (hg : g ∈ Y) : Below v C z i (Y.erase g) :=
  a.pool_pair hi (erase_subset _ _) (by rw [card_erase_of_mem hg, a.pool.1])

theorem Court.pool_whole (a : Court v C U S T X D Y R z k)
    (hi : i ∈ X) : Below v C z i Y := by
  obtain ⟨j, hj, sep⟩ := a.partner hi
  obtain ⟨Q, hQ, hqu, hq⟩ := a.peak hj
  exact a.triple_X hQ ⟨by rw [a.pool.1]; decide, a.pool.2⟩ (a.sep.mono_left hqu)
    a.arms.symm (a.sepY.symm.mono_right hqu) hi hj sep (hq.at a.cost)
    (fun _ h _ hg => a.pool_heads h hg) (fun _ h => (a.live _ h).1.2)

theorem Court.arm_pair (a : Court v C U S T X D Y R z k)
    (arm : Arm v C U X i K)
    (hJ : J.card = 2 ∧ J ⊆ C) (hu : Disjoint J U) (hk : Disjoint J K)
    (ht : t ∉ X) : Below v C k t J := by
  obtain ⟨j, hj, sep⟩ := a.partner arm.place
  obtain ⟨Q, hQ, hqu, hq⟩ := a.peak hj
  exact a.pair_L hQ arm.pair hJ (hu.symm.mono_left hqu) hk.symm
    (arm.apart.mono_right hqu) arm.place hj sep
    ((a.charge _ arm.place _ arm.charge).at a.reserve) (hq.at a.reserve) ht

theorem Court.mixed (a : Court v C U S T X D Y R z k)
    (hi : i ∈ X) (hj : j ∈ X) (sep : ¬ Parallel (jGraph v C S T) X i j)
    (hg : g ∈ U) (support : Clears v C S j (U.erase g))
    (hu : u ∈ Y) : Below v C z i {g,u} := by
  have hgu : g ≠ u := fun h => disjoint_left.mp a.sepY hg (h.symm ▸ hu)
  have hs : {g,u} ⊆ C := insert_subset (a.retained.2 hg) (singleton_subset_iff.mpr (a.pool.2 hu))
  have hd : Disjoint ({g,u} : Finset G) D := by
    simp [disjoint_left.mp a.sep hg, disjoint_right.mp a.arms hu]
  have he : Disjoint ({g,u} : Finset G) (U.erase g) := by
    simp [disjoint_right.mp a.sepY hu]
  exact a.pair_X ⟨by rw [card_erase_of_mem hg, a.retained.1],
    (erase_subset _ _).trans a.retained.2⟩ ⟨card_pair hgu, hs⟩
    (a.sep.mono_left (erase_subset _ _)) hd he hi hj sep (support.at a.cost)

section Build
variable [Fintype I] {P E Z : Finset I} {N B : I → Finset G} {f : I → G}
  {s r e p q α w : I} {d x y b l m : G}

theorem Shifted.left_arm (a : Shifted v C s P N U r E B Z e p q t d x y b l m α X w R z k)
    (n : Inventory C s P N) (hf : Floor v C s N) :
    Arm v C U X p {x,y} := by
  rw [← a.left_pair]
  exact ⟨a.chamber.first, n.pair p a.initial, disjoint_left.mpr
    (fun _ hx hu => a.ps n (n.unique _ _ _ hx (a.sub hu))), a.before hf p (a.ps n)⟩

theorem Shifted.other_arm (a : Shifted v C s P N U r E B Z e p q t d x y b l m α X w R z k)
    (n : Inventory C s P N) (hf : Floor v C s N) (hu : Covers v C U s U) :
    Arm v C U X α {b,l} := by
  have hold : Covers v C U α (offer s N U α) := by
    by_cases h : α = s
    · subst α; rwa [offer_here]
    rw [offer_off _ h]
    exact a.before hf _ h
  have hbl : ({b,l} : Finset G) ⊆ insert d (N q) := by
    rw [a.right_pool]; simp
  have hc : insert d (N q) ⊆ C :=
    insert_subset (n.quartet.2 (by rw [a.original]; exact mem_insert_self _ _)) (n.pair _ a.other).2
  have hsep : Disjoint (insert d (N q)) U := by
    refine disjoint_left.mpr ?_
    intro g hg hgu
    rcases mem_insert.mp hg with he | he
    · exact a.fresh (he ▸ hgu)
    exact a.qs n (n.unique _ _ _ he (a.sub hgu))
  exact ⟨a.arm, ⟨card_pair a.bl, hbl.trans hc⟩, hsep.mono_left hbl,
    fun _ hg => (hold.1 _ hg).trans a.dear.le, fun _ hg => (hold.2 _ hg).trans a.dear.le⟩

end Build
#print axioms Court.pool_whole
#print axioms Court.arm_pair
#print axioms Court.mixed
#print axioms Shifted.other_arm
end EFXNPlusFive.FreeHole
