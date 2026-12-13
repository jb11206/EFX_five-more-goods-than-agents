import EFXNPlusFive.CrossFrame

/-!
# One labelled stock for both crossing orientations

The old left pair is the one whose path ends at U. Its old holder
lies inside the failed side, so neither released packet can contain
both of its goods. Write the new pair x+b, the pool y+L, and the old
left pair x+y. The three goods in b+L are exactly the old right pair
plus the original spare d. Here b may be d.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U L : Finset G} {P E Z : Finset I}
  {s t r e p q i j : I} {N W B : I → Finset G} {f : I → G} {d x y b : G}
  [DecidableEq G] [DecidableEq I] [Fintype I]

theorem Frame.ps (a : Frame v C s P N U r E B Z e p q t) (n : Inventory C s P N) :
    p ≠ s := fun h => n.hole (h ▸ a.initial)

theorem Frame.qs (a : Frame v C s P N U r E B Z e p q t) (n : Inventory C s P N) :
    q ≠ s := fun h => n.hole (h ▸ a.other)

theorem Frame.stock_eq (a : Frame v C s P N U r E B Z e p q t)
    (n : Inventory C s P N) (hd : N s = insert d U) (hdu : d ∉ U) :
    N p ∪ insert d (N q) = B e ∪ B s := by
  have old (g : G) : g ∈ N p ∪ insert d (N q) ↔ g ∈ C ∧ g ∉ U := by
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact ⟨(n.pair p a.initial).2 h,
          fun hu => a.ps n (n.unique _ _ _ h (a.sub hu))⟩
      rcases mem_insert.mp h with h | h
      · subst g; exact ⟨n.quartet.2 (by rw [hd]; exact mem_insert_self _ _), hdu⟩
      exact ⟨(n.pair q a.other).2 h,
        fun hu => a.qs n (n.unique _ _ _ h (a.sub hu))⟩
    · rintro ⟨hc, hu⟩
      obtain ⟨k, hk⟩ := n.cover g
      have hke := (n.active.index hk).1 hc
      rcases mem_insert.mp hke with h | h
      · subst k; rw [hd] at hk
        exact mem_union_right _ (mem_insert.mpr (Or.inl ((mem_insert.mp hk).resolve_right hu)))
      rw [a.roots, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_union_left _ hk
      · exact mem_union_right _ (mem_insert_of_mem hk)
  have new (g : G) : g ∈ B e ∪ B s ↔ g ∈ C ∧ g ∉ U := by
    rw [← a.persistent]
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact ⟨a.inside _ a.active_pair h, fun hu => a.er (a.unique _ _ _ h hu)⟩
      · exact ⟨a.inside _ a.first.1 h, fun hu => a.distinct (a.unique _ _ _ h hu)⟩
    · rintro ⟨hc, hu⟩
      obtain ⟨k, hk⟩ := a.cover g
      have hke := (a.index hk).1 hc
      rw [a.trio, mem_insert, mem_insert, mem_singleton] at hke
      rcases hke with rfl | rfl | rfl
      · exact mem_union_left _ hk
      · exact mem_union_right _ hk
      · exact (hu hk).elim
  ext g; exact (old g).trans (new g).symm

structure Arms (v : I → G → ℝ) (C : Finset G) (s : I) (P : Finset I)
    (N : I → Finset G) (U : Finset G) (r : I) (E : Finset I) (B : I → Finset G)
    (Z : Finset I) (e p q t : I) (d x y b : G) (L : Finset G) :
    Prop extends Frame v C s P N U r E B Z e p q t where
  original : N s = insert d U
  fresh : d ∉ U
  left_pair : N p = {x,y}
  right_pool : insert d (N q) = insert b L
  new_pair : B e = {x,b}
  new_pool : B s = insert y L
  count : L.card = 2
  diff : x ≠ y
  split : Disjoint (N p) (insert b L)
  bn : b ∉ L

theorem Frame.arms (a : Frame v C s P N U r E B Z e p q t)
    (n : Inventory C s P N) (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N) :
    ∃ d x y b L, Arms v C s P N U r E B Z e p q t d x y b L := by
  obtain ⟨d, _, hdu, hd⟩ := a.spare n
  have eq := a.stock_eq n hd hdu
  have hdj : Disjoint (N p) (insert d (N q)) := by
    apply disjoint_left.mpr
    intro g hg hm
    rcases mem_insert.mp hm with h | h
    · subst g
      exact a.ps n (n.unique _ _ _ hg (by rw [hd]; exact mem_insert_self _ _))
    · exact a.different (n.unique _ _ _ hg h)
  have hdis : Disjoint (B e) (B s) :=
    disjoint_left.mpr fun _ he hs => a.es (a.unique _ _ _ he hs)
  have hn (j : I) (hj : j ∉ Z.erase s) : ¬ N p ⊆ B j :=
    fun h => (a.reject hv a.interior (a.before hf p (a.ps n)) hj).not_ge
      (value_mono_of_nonnegative v hv p h)
  obtain ⟨x, hxp, hxs⟩ := not_subset.mp (hn s (notMem_erase _ _))
  obtain ⟨y, hyp, hye⟩ := not_subset.mp (hn e (fun h => a.out (mem_of_mem_erase h)))
  have hsub : N p ⊆ B e ∪ B s := by rw [← eq]; exact subset_union_left
  have hxe := (mem_union.mp (hsub hxp)).resolve_right hxs
  have hys := (mem_union.mp (hsub hyp)).resolve_left hye
  have hxy : x ≠ y := fun h => hye (h ▸ hxe)
  have hp : N p = {x,y} := (eq_of_subset_of_card_le
    (insert_subset hxp (singleton_subset_iff.mpr hyp))
    (by rw [card_pair hxy, (n.pair p a.initial).1])).symm
  have hc : ((B e).erase x).card = 1 := by rw [card_erase_of_mem hxe, a.pair_size]
  obtain ⟨b, hb⟩ := card_eq_one.mp hc
  have hbe := mem_erase.mp (show b ∈ (B e).erase x by rw [hb]; exact mem_singleton_self _)
  have he : B e = {x,b} := by rw [← hb, insert_erase hxe]
  let L := (B s).erase y
  have hl : B s = insert y L := (insert_erase hys).symm
  have hlc : L.card = 2 := by unfold L; rw [card_erase_of_mem hys, a.first.2]
  have hbn : b ∉ L := fun hm => disjoint_left.mp hdis hbe.2 (mem_of_mem_erase hm)
  have hright : insert d (N q) = insert b L := by
    ext g
    constructor
    · intro hg
      have hnp := disjoint_right.mp hdj hg
      rw [hp, mem_insert, mem_singleton] at hnp
      have hm : g ∈ B e ∪ B s := eq ▸ mem_union_right _ hg
      rw [he, hl, mem_union, mem_insert, mem_singleton, mem_insert] at hm
      rw [mem_insert]; tauto
    · intro hg
      have hne : g ≠ x ∧ g ≠ y := by
        rcases mem_insert.mp hg with h | h
        · subst g; exact ⟨hbe.1, fun h => hye (h ▸ hbe.2)⟩
        · exact ⟨fun heq => hxs (heq ▸ mem_of_mem_erase h), (mem_erase.mp h).1⟩
      have hm : g ∈ B e ∪ B s := by
        rw [he, hl, mem_union, mem_insert, mem_singleton, mem_insert]
        rw [mem_insert] at hg; tauto
      rw [← eq, hp, mem_union, mem_insert, mem_singleton] at hm
      exact hm.resolve_left (fun h => h.elim hne.1 hne.2)
  exact ⟨d, x, y, b, L, a, hd, hdu, hp, hright, he, hl, hlc, hxy, hright ▸ hdj, hbn⟩

#print axioms Frame.arms
end EFXNPlusFive.FreeHole
