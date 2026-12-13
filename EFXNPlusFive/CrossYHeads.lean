import EFXNPlusFive.CrossFork

/-!
# Pay a head containing one new U atom

For a complement accessible off both arms the two ordinary heads
of Y+g are below the exterior reserve. The exceptional mixed head
needs the incumbent Y-head bill and is not assumed paid by N.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t h p α : I} {R A : I → Finset G} {k z g u x y b l m : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]

omit [DecidableEq I] [Fintype G] in
theorem insert_heads {test : Finset G → Prop} (hg : g ∉ J) (hc : J.card = 2)
    (base : test J) (mixed : ∀ u ∈ J, test {g,u}) :
    ∀ u ∈ insert g J, test ((insert g J).erase u) := by
  intro u hu
  by_cases hug : u = g
  · subst u; rwa [erase_insert hg]
  have hm := (mem_insert.mp hu).resolve_left hug
  have h1 : (J.erase u).card = 1 := by rw [card_erase_of_mem hm, hc]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  have hyJ : y ∈ J := mem_of_mem_erase (by rw [hy]; exact mem_singleton_self _)
  rw [erase_insert_of_ne (Ne.symm hug), hy]
  exact mixed _ hyJ

structure Across (v : I → G → ℝ) (C U S T : Finset G) (X : Finset I)
    (Y : Finset G) (z : G) (p α : I) (g : G) : Prop where
  member : g ∈ U
  left : Away v C U S T X g p
  right : Away v C U S T X g α
  mixed : ∀ i ∈ X, ∀ u ∈ Y, Below v C z i {g,u}

theorem Fork.across (a : Fork v C U S T X D Y R z k p α x y b l m)
    (h : Universal v C U S T X g) : Across v C U S T X Y z p α g :=
  ⟨h.1, h.2 _ a.left.place, h.2 _ a.right.place, fun _ hi _ hu => a.all_mixed h hi hu⟩

omit [DecidableEq I] in
theorem Court.replacement (a : Court v C U S T X D Y R z k)
    (hg : g ∈ U) (hu : u ∈ Y) :
    (insert g (Y.erase u)).card = 3 ∧ insert g (Y.erase u) ⊆ C := by
  have hgy := disjoint_left.mp a.sepY hg
  have hn : g ∉ Y.erase u := fun h => hgy (mem_of_mem_erase h)
  exact ⟨by rw [card_insert_of_notMem hn, card_erase_of_mem hu, a.pool.1],
    insert_subset (a.retained.2 hg) ((erase_subset _ _).trans a.pool.2)⟩

theorem Court.change_inside (a : Court v C U S T X D Y R z k)
    (hg : g ∈ U) (hu : u ∈ Y)
    (mix : ∀ i ∈ X, ∀ h ∈ Y, Below v C z i {g,h})
    (hi : i ∈ X) :
    ∀ h ∈ insert g (Y.erase u), Below v C z i ((insert g (Y.erase u)).erase h) :=
  insert_heads (fun h => disjoint_left.mp a.sepY hg (mem_of_mem_erase h))
    (by rw [card_erase_of_mem hu, a.pool.1]) (a.pool_heads hi hu)
    (fun _ hm => mix _ hi _ (mem_of_mem_erase hm))

theorem Fork.change_live (a : Fork v C U S T X D Y R z k p α x y b l m)
    (r : Across v C U S T X Y z p α g) (hu : u ∈ Y) (ht : t ∉ X) :
    ∀ h ∈ insert g (Y.erase u),
      value v t ((insert g (Y.erase u)).erase h) ≤ value v t (R t) := by
  apply insert_heads (test := fun D => value v t D ≤ value v t (R t))
    (fun h => disjoint_left.mp a.sepY r.member (mem_of_mem_erase h))
    (by rw [card_erase_of_mem hu, a.pool.1]) ((a.live t ht).1.2 u hu)
  intro h hh
  have hy := mem_of_mem_erase hh
  exact ((a.outer_mixed r.member r.left r.right (a.pool.2 hy)
    (disjoint_right.mp a.sepY hy) ht).lt (a.cheap t ht)).le

theorem Fork.change_X (a : Fork v C U S T X D Y R z k p α x y b l m)
    (r : Across v C U S T X Y z p α g) (hu : u ∈ Y) (hi : i ∈ X)
    (other : Away v C U S T X g i) : Below v C z i (insert g (Y.erase u)) := by
  obtain ⟨j, hj, sep, support⟩ := other
  have h := a.replacement r.member hu
  have hQ := a.rest_shape r.member
  have hd : Disjoint (insert g (Y.erase u)) D :=
    disjoint_insert_left.mpr ⟨disjoint_left.mp a.sep r.member, a.arms.symm.mono_left (erase_subset _ _)⟩
  have he : Disjoint (insert g (Y.erase u)) (U.erase g) :=
    disjoint_insert_left.mpr ⟨notMem_erase _ _, a.sepY.symm.mono (erase_subset _ _) (erase_subset _ _)⟩
  exact a.triple_X hQ ⟨by rw [h.1]; decide, h.2⟩
    (a.sep.mono_left (erase_subset _ _)) hd he hi hj sep (support.at a.cost)
    (fun _ ht => a.change_inside r.member hu r.mixed ht)
    (fun _ ht => a.change_live r hu ht)

theorem Fork.change_L (a : Fork v C U S T X D Y R z k p α x y b l m)
    (r : Across v C U S T X Y z p α g) (hu : u ∈ Y) (hne : u ≠ m) (ht : t ∉ X) :
    Below v C k t (insert g (Y.erase u)) := by
  have h := a.replacement r.member hu
  have hQ := a.rest_shape r.member
  have he : Disjoint (insert g (Y.erase u)) (U.erase g) :=
    disjoint_insert_left.mpr ⟨notMem_erase _ _, a.sepY.symm.mono (erase_subset _ _) (erase_subset _ _)⟩
  have outer (i : I) (hi : i ∉ X) :
      ∀ h ∈ insert g (Y.erase u), Below v C k i ((insert g (Y.erase u)).erase h) := by
    apply insert_heads (fun h => disjoint_left.mp a.sepY r.member (mem_of_mem_erase h))
      (by rw [card_erase_of_mem hu, a.pool.1]) (a.side_low hu hne hi)
    intro h hh
    have hy := mem_of_mem_erase hh
    exact a.outer_mixed r.member r.left r.right (a.pool.2 hy) (disjoint_right.mp a.sepY hy) hi
  have test (i : I) (K : Finset G) (arm : Arm v C U X i K)
      (off : Away v C U S T X g i) (safe : Disjoint K (Y.erase u)) :
      Below v C k t (insert g (Y.erase u)) := by
    obtain ⟨j, hj, sep, ps⟩ := off
    have ha := disjoint_insert_right.mpr ⟨disjoint_right.mp arm.apart r.member, safe⟩
    exact a.triple_L hQ arm.pair ⟨by rw [h.1]; decide, h.2⟩ he.symm ha
      (arm.apart.mono_right (erase_subset _ _)) arm.place hj sep
      (a.charge _ arm.place _ arm.charge) ps
      (fun _ hx => a.change_inside r.member hu r.mixed hx) outer ht
  rcases a.avoid hu hne with h | h
  · exact test _ _ a.left r.left h
  exact test _ _ a.right r.right h

theorem Fork.universal_heads (a : Fork v C U S T X D Y R z k p α x y b l m)
    (h : Universal v C U S T X g) (hi : i ∈ X) :
    ∀ u ∈ insert g Y, Below v C z i ((insert g Y).erase u) := by
  intro u hu
  by_cases hug : u = g
  · subst u; rw [erase_insert (disjoint_left.mp a.sepY h.1)]; exact a.pool_whole hi
  rw [erase_insert_of_ne (Ne.symm hug)]
  exact a.change_X (a.across h) ((mem_insert.mp hu).resolve_left hug) hi (h.2 _ hi)

#print axioms Fork.change_L
#print axioms Fork.universal_heads
end EFXNPlusFive.FreeHole
