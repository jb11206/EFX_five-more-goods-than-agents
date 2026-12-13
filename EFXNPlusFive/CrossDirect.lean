import EFXNPlusFive.CrossSeparation
import Mathlib.Tactic.Linarith

/-!
# The only way the new pair can stop at the entry

If the terminal pair stays at the entry, acyclicity keeps every other
exterior pure seat fixed. Its last released pair therefore cannot make
a strict improvement: away from the entry the whole head bill was paid,
and at the entry the two arm inequalities imply the same bound. Equality
forces a literal copy of the old right pair in the residual triple.
-/

namespace EFXNPlusFive.FreeHole
open Finset Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J K L : Finset G} {P E Z : Finset I}
  {s t r e p q i j k u : I} {N W B X : I → Finset G} {f : I → G} {d x y b l m : G}
  [DecidableEq G] [DecidableEq I] [Fintype I]

theorem Frame.entry_fixed (a : Frame v C s P N U r E B Z e p q t)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i))
    (clear : Quartet.Clear (edge v s N)) (stop : t = e)
    (hi : i ∉ Z) (hit : i ≠ t) : N i = B i := by
  classical
  by_contra hn
  let S := (univ \ Z).filter fun j => j ≠ t ∧ N j ≠ B j
  have hm : i ∈ S := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hi⟩, hit, hn⟩
  obtain ⟨j, hj, hsrc⟩ := clear S ⟨i, hm⟩
  obtain ⟨hjK, hjt, hne⟩ := mem_filter.mp hj
  have hjz := (mem_sdiff.mp hjK).2
  obtain ⟨_, k, hk, he⟩ := mem_lifted.mp (a.pure hjz hjt)
  obtain ⟨hkK, hkE⟩ := mem_sdiff.mp hk
  have hkt : k ≠ t := fun h => hkE ((h.trans stop).symm ▸ a.active_pair)
  have hks : k ≠ s := fun h => hkE (h.symm ▸ a.first.1)
  have hjs : j ≠ s := fun h => hjz (h.symm ▸ a.side.hole)
  have hnk : N k ≠ B k := by
    intro h
    obtain ⟨g, _, hg⟩ := a.bare _ hkE
    have hbk : g ∈ B k := by rw [hg]; exact mem_singleton_self _
    have hjk : j = k := n.unique _ _ _ (he.symm ▸ hbk) (h.symm ▸ hbk)
    exact hne (hjk.symm ▸ h)
  have he' := lt_of_le_of_ne (a.gain.1 k hks) ((generic k).ne hnk)
  apply hsrc k (mem_filter.mpr ⟨hkK, hkt, hnk⟩)
  exact ⟨hks, hjs, by rwa [he]⟩

theorem Frame.release_out (a : Frame v C s P N U r E B Z e p q t)
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N)
    (hi : i ≠ s) (hJ : J ⊆ B s) (hbuy : value v i (N i) ≤ value v i J) : i ∉ Z := by
  intro hiz
  exact (a.reject hv hiz (a.before hf i hi) (notMem_erase s Z)).not_ge
    (hbuy.trans (value_mono_of_nonnegative v hv i hJ))

theorem Arms.xin (a : Arms v C s P N U r E B Z e p q t d x y b L) : x ∈ N p := by
  rw [a.left_pair]; exact mem_insert_self _ _

theorem Arms.yin (a : Arms v C s P N U r E B Z e p q t d x y b L) : y ∈ N p := by
  rw [a.left_pair]; exact mem_insert_of_mem (mem_singleton_self _)

theorem Arms.xb (a : Arms v C s P N U r E B Z e p q t d x y b L) : x ≠ b :=
  fun h => disjoint_left.mp a.split a.xin (h.symm ▸ mem_insert_self _ _)

theorem Arms.yb (a : Arms v C s P N U r E B Z e p q t d x y b L) : y ≠ b :=
  fun h => disjoint_left.mp a.split a.yin (h.symm ▸ mem_insert_self _ _)

theorem Arms.xL (a : Arms v C s P N U r E B Z e p q t d x y b L) : x ∉ L :=
  fun h => disjoint_left.mp a.split a.xin (mem_insert_of_mem h)

theorem Arms.yL (a : Arms v C s P N U r E B Z e p q t d x y b L) : y ∉ L :=
  fun h => disjoint_left.mp a.split a.yin (mem_insert_of_mem h)

theorem Arms.equality (a : Arms v C s P N U r E B Z e p q t d x y b L)
    (n : Inventory C s P N)
    (hi : i ∉ Z) (hJ : J ⊆ B s) (hc : J.card = 2) (he : N i = J) :
    i = q ∧ q = t ∧ N q = L ∧ b = d := by
  have hip : i ∈ P := by
    by_contra hn
    obtain ⟨g, _, hg⟩ := n.bare i (fun h => hi (h.symm ▸ a.side.hole)) hn
    rw [← he, hg, card_singleton] at hc
    omega
  have hiq : i = q := by
    have hm := hip
    rw [a.roots, mem_insert, mem_singleton] at hm
    exact hm.resolve_left (fun h => hi (h.symm ▸ a.interior))
  subst i
  have hqt : q = t := by_contra fun h => a.lifted_bare n (a.pure hi h) hip
  have hsub : N q ⊆ L := by
    intro g hg
    have hm := hJ (he ▸ hg)
    rw [a.new_pool] at hm
    exact (mem_insert.mp hm).resolve_left (fun h => a.different
      (n.unique _ _ _ (h.symm ▸ a.yin) hg))
  have hq : N q = L :=
    eq_of_subset_of_card_le hsub (by rw [a.count, (n.pair _ a.other).1])
  have hb : b ∈ insert d (N q) := by rw [a.right_pool]; exact mem_insert_self _ _
  rw [hq] at hb
  exact ⟨rfl, hqt, hq, (mem_insert.mp hb).resolve_right a.bn⟩

variable [Fintype G]

theorem Arms.no_dual_claim (a : Arms v C s P N U r E B Z e p q t d x y b L)
    (n : Chosen v C W s P N) (h8 : C.card = 8) (hv : ∀ i g, 0 ≤ v i g)
    (generic : ∀ i, Function.Injective (value v i)) (hf : Floor v C s N)
    (hu : Covers v C U s U) (quiet : QuietFor v C s (some U))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (hi : i ∉ Z) (hB : value v i (N i) ≤ value v i (B e))
    (hJ : J ⊆ B s) (h2 : J.card = 2) : value v i J ≤ value v i (N i) := by
  have path := a.dominates n.toInventory generic hi
  rw [a.new_pool] at hJ
  by_cases hy : y ∈ J
  · have hc : (J.erase y).card = 1 := by rw [card_erase_of_mem hy, h2]
    obtain ⟨l, hl⟩ := card_eq_one.mp hc
    have hly := mem_erase.mp (show l ∈ J.erase y by rw [hl]; exact mem_singleton_self _)
    have hlL := (mem_insert.mp (hJ hly.2)).resolve_left hly.1
    have hbl : b ≠ l := fun h => a.bn (h.symm ▸ hlL)
    have hleft := a.left_paid n h8 hv generic hf hu quiet no path
    have hright := a.descendant n h8 hv hf path
      (show ({b,l} : Finset G) ⊆ insert b L from insert_subset_insert b
        (singleton_subset_iff.mpr hlL)) (card_pair hbl)
    have hj : J = {y,l} := by rw [← hl, insert_erase hy]
    rw [a.new_pair] at hB
    rw [a.left_pair] at hleft
    rw [hj]
    simp only [value, sum_pair a.xb, sum_pair a.diff, sum_pair hbl,
      sum_pair (Ne.symm hly.1)] at hB hleft hright ⊢
    linarith
  · have hsub : J ⊆ L := fun _ hg =>
      (mem_insert.mp (hJ hg)).resolve_left (fun h => hy (h ▸ hg))
    exact a.descendant n h8 hv hf path (hsub.trans (subset_insert _ _)) h2

theorem Arms.stopped (a : Arms v C s P N U r E B Z e p q t d x y b L)
    (n : Chosen v C W s P N) (h8 : C.card = 8) (hv : ∀ i g, 0 ≤ v i g)
    (generic : ∀ i, Function.Injective (value v i)) (hf : Floor v C s N)
    (hu : Covers v C U s U) (quiet : QuietFor v C s (some U))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (stop : t = e) :
    q = t ∧ N q = L ∧ b = d := by
  obtain ⟨J, hJ, hc, ⟨i, his, hbuy⟩, hpaid⟩ := a.release
  have hi := a.release_out hv hf his hJ hbuy
  have he : N i = J := by
    apply generic i
    apply le_antisymm hbuy
    by_cases hit : i = t
    · have hie := hit.trans stop
      exact a.no_dual_claim n h8 hv generic hf hu quiet no hi (by
        rw [hie]; exact a.gain.1 e a.es) hJ hc
    rw [a.entry_fixed n.toInventory generic n.clear stop hi hit]
    exact hpaid i his
  exact (a.equality n.toInventory hi hJ hc he).2

#print axioms Arms.no_dual_claim
#print axioms Arms.stopped
end EFXNPlusFive.FreeHole
