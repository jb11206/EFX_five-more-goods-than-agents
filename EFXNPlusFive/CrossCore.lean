import EFXNPlusFive.CrossCharge

/-!
# A minimal two-hole pure neighbourhood at the actual head price

Take a smallest two-deficient subset of the failed terminal side,
using the genuine H(U) eligibility graph. Its pure labels are exactly
its current bare seats. Reading the left path backwards shows that the
original pair seat p belongs to the subset, and that p and the old
vacancy can be exposed simultaneously. No assumption that p, q or the
entry retained their original seats is needed.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching Quartet VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C U J L : Finset G} {P E Z X Y : Finset I}
  {s t r e p q i j α w : I} {N W B : I → Finset G} {f : I → G} {d x y b l m : G}
  [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]

/-- Actual pure receipts paying the active floor and the heads of U. -/
noncomputable def headS (v : I → G → ℝ) (C U : Finset G) (i : I) : Finset G := by
  classical
  exact univ.filter fun g => g ∉ C ∧ Covers v C U i {g}

omit [DecidableEq I] [Fintype I] in
@[simp] theorem mem_headS {g : G} :
    g ∈ headS v C U i ↔ g ∉ C ∧ Covers v C U i {g} := by
  classical
  simp [headS]

/-- The core has rank exactly two short; no proper subset does. -/
structure TwoCore (R : I → Finset G) (X : Finset I) : Prop where
  count : X.card = (X.biUnion R).card + 2
  proper : ∀ Y ⊂ X, Y.card ≤ (Y.biUnion R).card + 1

omit [Fintype G] [Fintype I] [DecidableEq I] in
theorem two_core {R : I → Finset G}
    (hz : Z.card = (Z.biUnion R).card + 2)
    (hall : ∀ Y ⊆ Z, Y.card ≤ (Y.biUnion R).card + 2) :
    ∃ X ⊆ Z, TwoCore R X := by
  let all := Z.powerset.filter fun Y => Y.card = (Y.biUnion R).card + 2
  obtain ⟨X, hx, hmin⟩ := exists_min_image all Finset.card
    ⟨Z, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hz⟩⟩
  obtain ⟨h, he⟩ := mem_filter.mp hx
  have hX := mem_powerset.mp h
  refine ⟨X, hX, he, ?_⟩
  intro Y hy
  have hs := hy.1.trans hX
  have hlt := card_lt_card hy
  have hne : Y.card ≠ (Y.biUnion R).card + 2 := fun heq =>
    hlt.not_ge (hmin Y (mem_filter.mpr ⟨mem_powerset.mpr hs, heq⟩))
  have := hall Y hs
  omega

omit [Fintype G] [Fintype I] in
theorem TwoCore.expose {R : I → Finset G} (a : TwoCore R X) (hi : i ∈ X) :
    ∃ j ∈ X.erase i, Seats R ((X.erase i).erase j) (X.biUnion R) := by
  apply seats_one_vacant (biUnion_subset_biUnion_of_subset_left R (erase_subset _ _))
  · rw [card_erase_of_mem hi, a.count]; omega
  · intro Y hy
    exact a.proper Y (ssubset_of_subset_of_ne (hy.trans (erase_subset _ _))
      (fun h => notMem_erase _ _ (hy (h.symm ▸ hi))))

omit [Fintype G] in
theorem Cross.bare_paid (a : Cross v C s N U r E B Z e)
    (i : I) (his : i ≠ s) : Covers v C U i (B i) := by
  refine ⟨(a.paid i his).1, ?_⟩
  rw [← a.persistent]
  exact (a.paid i his).2.2

theorem Cross.local_bound (a : Cross v C s N U r E B Z e) (Y : Finset I) :
    (Y \ E).biUnion B ⊆ Y.biUnion (headS v C U) ∧
      ((Y \ E).biUnion B).card = (Y \ E).card := by
  constructor
  · intro g hg
    obtain ⟨i, hi, hgi⟩ := mem_biUnion.mp hg
    obtain ⟨hiY, hiE⟩ := mem_sdiff.mp hi
    have his : i ≠ s := fun h => hiE (h.symm ▸ a.first.1)
    obtain ⟨u, hu, he⟩ := a.bare i hiE
    rw [he, mem_singleton] at hgi
    subst g
    exact mem_biUnion.mpr ⟨i, hiY, mem_headS.mpr ⟨hu, he ▸ a.bare_paid i his⟩⟩
  · rw [card_biUnion (a.disjoint _), sum_eq_card_nsmul (b := 1)]
    · simp
    · intro i hi
      obtain ⟨_, _, he⟩ := a.bare _ (mem_sdiff.mp hi).2
      rw [he, card_singleton]

theorem Cross.local_core (a : Cross v C s N U r E B Z e)
    (hv : ∀ i g, 0 ≤ v i g) :
    ∃ X ⊆ Z, TwoCore (headS v C U) X ∧ s ∈ X ∧ r ∈ X ∧
      (X \ E).biUnion B = X.biUnion (headS v C U) := by
  have cap (Y : Finset I) (hy : Y ⊆ Z) : Y ∩ E ⊆ {s,r} := by
    intro i hi
    obtain ⟨hiY, hiE⟩ := mem_inter.mp hi
    rw [a.trio] at hiE
    exact (mem_insert.mp hiE).resolve_left (fun h => a.out (h ▸ hy hiY))
  have hcount : (Z ∩ E).card = 2 := by
    have heq := Subset.antisymm (cap Z Subset.rfl)
      (insert_subset (mem_inter.mpr ⟨a.side.hole, a.first.1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_mem_erase a.fixed, a.second.1⟩)))
    rw [heq, card_pair a.distinct]
  have he : (Z \ E).biUnion B = Z.biUnion (headS v C U) := by
    refine Subset.antisymm (a.local_bound Z).1 ?_
    intro g hg
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hg
    obtain ⟨hgc, hpay⟩ := mem_headS.mp hm
    obtain ⟨j, hj⟩ := a.cover g
    have hjE : j ∉ E := fun h => hgc (a.inside j h hj)
    obtain ⟨x, _, he⟩ := a.bare _ hjE
    have hbg : B j = {g} := by
      have h : g = x := mem_singleton.mp (he ▸ hj)
      rw [he, h]
    have hjz : j ∈ Z := by
      by_contra hn
      have hlt := a.reject hv hi hpay (j := j) (fun h => hn (mem_of_mem_erase h))
      rw [hbg] at hlt
      exact lt_irrefl _ hlt
    exact mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨hjz, hjE⟩, hj⟩
  have hc : Z.card = (Z.biUnion (headS v C U)).card + 2 := by
    rw [← he, (a.local_bound Z).2]
    have := card_sdiff_add_card_inter Z E
    omega
  have bound (Y : Finset I) (hy : Y ⊆ Z) :
      Y.card ≤ (Y.biUnion (headS v C U)).card + 2 := by
    have h₁ := card_le_card (cap Y hy)
    rw [card_pair a.distinct] at h₁
    have h₂ := card_le_card (a.local_bound Y).1
    rw [(a.local_bound Y).2] at h₂
    have := card_sdiff_add_card_inter Y E
    omega
  obtain ⟨X, hX, core⟩ := two_core hc bound
  have h₁ := card_le_card (cap X hX)
  rw [card_pair a.distinct] at h₁
  have h₂ := card_le_card (a.local_bound X).1
  rw [(a.local_bound X).2] at h₂
  have h₃ := card_sdiff_add_card_inter X E
  have h₄ := core.count
  have hs : X ∩ E = {s,r} := eq_of_subset_of_card_le
    (cap X hX) (by rw [card_pair a.distinct]; omega)
  refine ⟨X, hX, core, (mem_inter.mp (hs.symm ▸ mem_insert_self _ _)).1,
    (mem_inter.mp (hs.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1, ?_⟩
  exact eq_of_subset_of_card_le (a.local_bound X).1 (by rw [(a.local_bound X).2]; omega)

theorem Frame.closed_left (a : Frame v C s P N U r E B Z e p q t)
    (n : Inventory C s P N) (hf : Floor v C s N)
    (he : (Y \ E).biUnion B = Y.biUnion (headS v C U))
    (hr : r ∈ Y) : p ∈ Y := by
  suffices ∀ i, Walk (link s P N B) p i → i ∈ Y → p ∈ Y from this _ a.left hr
  intro i path
  induction path with
  | refl => exact id
  | @tail j i _ h ih =>
    intro hi
    obtain ⟨_, his, hip, _, hji⟩ := h
    obtain ⟨g, hg, heq⟩ := n.bare i his hip
    have hm : g ∈ Y.biUnion (headS v C U) :=
      mem_biUnion.mpr ⟨i, hi, mem_headS.mpr ⟨hg, heq ▸ a.before hf i his⟩⟩
    rw [← he] at hm
    obtain ⟨k, hk, hgk⟩ := mem_biUnion.mp hm
    have hjk := a.unique j k g (by rw [hji, heq]; exact mem_singleton_self _) hgk
    exact ih (hjk.symm ▸ (mem_sdiff.mp hk).1)

theorem Frame.initial_seats (a : Frame v C s P N U r E B Z e p q t)
    (n : Inventory C s P N) (hf : Floor v C s N)
    (hX : X ⊆ Z) (core : TwoCore (headS v C U) X) (hs : s ∈ X) (hp : p ∈ X) :
    Seats (headS v C U) ((X.erase s).erase p) (X.biUnion (headS v C U)) := by
  have sub : (X.erase s).erase p ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
  refine MatchOn.seats ((hall_iff_matchOn _ _).mp ?_)
    (biUnion_subset_biUnion_of_subset_left _ sub) ?_
  · intro Y hy
    by_contra h
    have hlt := lt_of_not_ge h
    have hsY : s ∉ Y := fun hy' => notMem_erase _ _ (mem_of_mem_erase (hy hy'))
    have hpY : p ∉ Y := fun hy' => notMem_erase _ _ (hy hy')
    have hsub : Y ∩ E ⊆ {r} := by
      intro i hi
      obtain ⟨hiY, hiE⟩ := mem_inter.mp hi
      rw [a.trio, mem_insert, mem_insert, mem_singleton] at hiE
      exact mem_singleton.mpr ((hiE.resolve_left (fun h => a.out (h ▸ hX (sub (hy hiY))))).resolve_left
        (fun h => hsY (h ▸ hiY)))
    have h₁ := card_le_card hsub
    rw [card_singleton] at h₁
    have h₂ := card_le_card (a.local_bound Y).1
    rw [(a.local_bound Y).2] at h₂
    have h₃ := card_sdiff_add_card_inter Y E
    have he : Y ∩ E = {r} := eq_of_subset_of_card_le hsub (by rw [card_singleton]; omega)
    have hr : r ∈ Y := (mem_inter.mp (he.symm ▸ mem_singleton_self _)).1
    apply hpY
    exact a.closed_left n hf (eq_of_subset_of_card_le (a.local_bound Y).1
      (by rw [(a.local_bound Y).2]; omega)) hr
  · rw [card_erase_of_mem (mem_erase.mpr ⟨a.ps n, hp⟩), card_erase_of_mem hs, core.count]
    omega

/-- The H graph is two short and the original left seat and vacancy are a basis
of its two-hole system. The physical current bare seats realise all labels. -/
structure Chamber (v : I → G → ℝ) (C U : Finset G) (s r p : I)
    (Z E X : Finset I) (B : I → Finset G) : Prop extends TwoCore (headS v C U) X where
  sub : X ⊆ Z
  hole : s ∈ X
  triple : r ∈ X
  first : p ∈ X
  labels : (X \ E).biUnion B = X.biUnion (headS v C U)
  active : Seats (headS v C U) ((X.erase s).erase p) (X.biUnion (headS v C U))

theorem Frame.chamber (a : Frame v C s P N U r E B Z e p q t)
    (n : Inventory C s P N) (hf : Floor v C s N) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ X, Chamber v C U s r p Z E X B := by
  obtain ⟨X, hX, core, hs, hr, labels⟩ := a.local_core hv
  have hp := a.closed_left n hf labels hr
  exact ⟨X, core, hX, hs, hr, hp, labels, a.initial_seats n hf hX core hs hp⟩

#print axioms TwoCore.expose
#print axioms Frame.chamber
end EFXNPlusFive.FreeHole
