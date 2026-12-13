import EFXNPlusFive.TwoFlexibleReduction
import EFXNPlusFive.PairFill

/-!
# Qualified two-pair placements at one physical vacancy

The two paired rows, the pair labels and all singleton positions may
change. The unused quartet is recorded at the vacant index, not as an
allocated receipt. Its witness can be the omitted row.
-/

namespace EFXNPlusFive.FreeHole

open Finset

variable {I G : Type*} {v : I → G → ℝ} {C : Finset G} {P : Finset I}
  {W A : I → Finset G} {s : I}

structure Inventory (C : Finset G) (s : I) (P : Finset I) (A : I → Finset G) : Prop where
  two : P.card = 2
  hole : s ∉ P
  quartet : (A s).card = 4 ∧ A s ⊆ C
  pair : ∀ i ∈ P, (A i).card = 2 ∧ A i ⊆ C
  bare : ∀ i, i ≠ s → i ∉ P → ∃ q, q ∉ C ∧ A i = {q}
  cover : ∀ g, ∃ i, g ∈ A i
  unique : ∀ i j g, g ∈ A i → g ∈ A j → i = j

structure Qualified (v : I → G → ℝ) (C : Finset G) (W : I → Finset G)
    (s : I) (P : Finset I) (A : I → Finset G) : Prop extends Inventory C s P A where
  witness : ∃ i, ∀ g ∈ C, v i g ≤ value v i (A s)
  floor : ∀ i, i ≠ s → value v i (W i) ≤ value v i (A i)

/-- Select a largest active packet; every other active packet must then
be a pair. A larger union would itself give a complete literal EFX map. -/
theorem hole_exists [Fintype G] [DecidableEq G] (u : PaidThree v C P W)
    (h8 : C.card = 8) (no : ¬∃ a : OwnerMap I G, IsEFX v a) :
    ∃ s ∈ P, ∀ i ∈ P, i ≠ s → (W i).card = 2 := by
  classical
  have hne : P.Nonempty := card_pos.mp (by rw [u.three]; omega)
  obtain ⟨s, hs, hmax⟩ := exists_max_image P (fun i => (W i).card) hne
  have hsub : P.biUnion W ⊆ C :=
    biUnion_subset_iff_forall_subset.mpr fun i hi => (u.active i hi).2
  have hneC : P.biUnion W ≠ C := by
    intro he
    apply no
    apply exists_efx_of_bundles v W _ u.unique u.efx
    intro x
    by_cases hx : x ∈ C
    · rw [← he] at hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      exact ⟨i, hi⟩
    · exact u.outside x hx
  have hlt := card_lt_card (ssubset_of_subset_of_ne hsub hneC)
  have hd : (↑P : Set I).PairwiseDisjoint W :=
    fun _ _ _ _ hij => disjoint_left.mpr (fun {_} h1 h2 => hij (u.unique _ _ _ h1 h2))
  rw [card_biUnion hd, ← add_sum_erase P (fun i => (W i).card) hs] at hlt
  refine ⟨s, hs, ?_⟩
  intro i hi his
  have hle := (u.active i hi).1
  by_contra hn
  have hgt : 2 < (W i).card := by omega
  have hsum : (∑ _j ∈ P.erase s, 2 : ℕ) < ∑ j ∈ P.erase s, (W j).card :=
    sum_lt_sum (fun j hj => (u.active j (mem_erase.mp hj).2).1)
      ⟨i, mem_erase.mpr ⟨his, hi⟩, hgt⟩
  have hcard : (P.erase s).card = 2 := by rw [card_erase_of_mem hs, u.three]
  have hlo : 4 < ∑ j ∈ P.erase s, (W j).card := by simpa [hcard] using hsum
  have hsmax : (W i).card ≤ (W s).card := hmax i hi
  omega

theorem release [DecidableEq I] [DecidableEq G] (u : PaidThree v C P W)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8) (hs : s ∈ P)
    (hp : ∀ i ∈ P, i ≠ s → (W i).card = 2) :
    ∃ A, Qualified v C W s (P.erase s) A ∧ W s ⊆ A s ∧ ∀ i, i ≠ s → A i = W i := by
  let R := P.erase s
  let V := C \ R.biUnion W
  have hr : R.card = 2 := by unfold R; rw [card_erase_of_mem hs, u.three]
  have hsub : R.biUnion W ⊆ C :=
    biUnion_subset_iff_forall_subset.mpr fun i hi => (u.active i (mem_erase.mp hi).2).2
  have hp' (i : I) (hi : i ∈ R) : (W i).card = 2 :=
    hp i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  have hd : (↑R : Set I).PairwiseDisjoint W :=
    fun _ _ _ _ hij => disjoint_left.mpr (fun {_} h1 h2 => hij (u.unique _ _ _ h1 h2))
  have hv4 : V.card = 4 := by
    unfold V
    rw [card_sdiff_of_subset hsub, h8, card_biUnion hd, sum_eq_card_nsmul hp', hr]
    rfl
  have hsep (x : G) (hx : x ∈ V) (j : I) (hj : j ≠ s) : x ∉ W j := by
    intro hmem
    by_cases hP : j ∈ P
    · exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj, hP⟩, hmem⟩)
    obtain ⟨q, hq, hb⟩ := u.bare j hP
    rw [hb, mem_singleton] at hmem
    exact hq (hmem ▸ (mem_sdiff.mp hx).1)
  have hws : W s ⊆ V := by
    intro x hx
    refine mem_sdiff.mpr ⟨(u.active s hs).2 hx, ?_⟩
    intro hm
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hm
    exact (mem_erase.mp hj).1 (u.unique j s _ hxj hx)
  let A (i : I) := if i = s then V else W i
  have hAs : A s = V := ite_eq_left rfl
  have hAo (i : I) (hi : i ≠ s) : A i = W i := ite_eq_right hi
  refine ⟨A, ⟨⟨hr, notMem_erase _ _, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, by rwa [hAs], hAo⟩
  · rw [hAs]; exact ⟨hv4, sdiff_subset⟩
  · intro i hi
    rw [hAo i (mem_erase.mp hi).1]
    exact ⟨hp' i hi, (u.active _ (mem_erase.mp hi).2).2⟩
  · intro i hi hn
    rw [hAo i hi]
    exact u.bare _ (fun hh => hn (mem_erase.mpr ⟨hi, hh⟩))
  · intro x
    by_cases hx : x ∈ C
    · by_cases hmem : x ∈ R.biUnion W
      · obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hmem
        exact ⟨i, by rwa [hAo i (mem_erase.mp hi).1]⟩
      · exact ⟨s, by rw [hAs]; exact mem_sdiff.mpr ⟨hx, hmem⟩⟩
    obtain ⟨i, hi⟩ := u.outside x hx
    have hn : i ≠ s := by rintro rfl; exact hx ((u.active _ hs).2 hi)
    exact ⟨i, by rwa [hAo i hn]⟩
  · intro i j x hi hj
    by_cases his : i = s
    · subst i
      rw [hAs] at hi
      by_contra hn
      rw [hAo j (Ne.symm hn)] at hj
      exact hsep x hi _ (Ne.symm hn) hj
    rw [hAo i his] at hi
    by_cases hjs : j = s
    · subst j
      rw [hAs] at hj
      exact (hsep x hj i his hi).elim
    rw [hAo j hjs] at hj
    exact u.unique _ _ x hi hj
  · refine ⟨s, fun g hg => ?_⟩
    rw [hAs]
    exact (u.paid s g hg).trans (value_mono_of_nonnegative v hv s hws)
  · intro i hi
    rw [hAo i hi]


/-- Rotating intact occupied packets leaves the quartet, its witness,
and the old valuation floors unchanged or improved. -/
theorem Qualified.permute (h : Qualified v C W s P A) (σ : Equiv.Perm I)
    (hs : σ s = s) (hgain : ∀ i, i ≠ s → value v i (A i) ≤ value v i (A (σ i))) :
    Qualified v C W s (P.map σ.symm.toEmbedding) (fun i => A (σ i)) := by
  have hp (i : I) : i ∈ P.map σ.symm.toEmbedding ↔ σ i ∈ P := by
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      simpa using hj
    · intro hi
      exact mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply _⟩
  refine ⟨⟨by rw [card_map, h.two], ?_, by rw [hs]; exact h.quartet,
    fun i hi => h.pair _ ((hp i).1 hi), ?_, ?_, ?_⟩, ?_,
    fun i hi => (h.floor _ hi).trans (hgain i hi)⟩
  · rw [hp, hs]; exact h.hole
  · intro i hi hn
    exact h.bare (σ i) (fun he => hi (σ.injective (he.trans hs.symm)))
      (fun hm => hn ((hp i).2 hm))
  · intro g
    obtain ⟨i, hi⟩ := h.cover g
    exact ⟨σ.symm i, by simpa using hi⟩
  · exact fun i j g hi hj => σ.injective (h.unique _ _ g hi hj)
  · rw [hs]; exact h.witness

variable [Fintype I] [DecidableEq I]

structure Chosen (v : I → G → ℝ) (C : Finset G) (W : I → Finset G)
    (s : I) (P : Finset I) (A : I → Finset G) : Prop extends Qualified v C W s P A where
  maximal : ∀ {P' B}, Qualified v C W s P' B →
    (∑ i ∈ univ.erase s, value v i (B i)) ≤ ∑ i ∈ univ.erase s, value v i (A i)

theorem maximise [Fintype G] (start : Qualified v C W s P A) :
    ∃ P' B, Chosen v C W s P' B := by
  classical
  let all := univ.filter (fun B => ∃ P', Qualified v C W s P' B)
  have hne : all.Nonempty := ⟨A, mem_filter.mpr ⟨mem_univ _, P, start⟩⟩
  obtain ⟨B, hb, hmax⟩ := exists_max_image all
    (fun B => ∑ i ∈ univ.erase s, value v i (B i)) hne
  obtain ⟨P', hp⟩ := (mem_filter.mp hb).2
  exact ⟨P', B, hp, fun h => hmax _ (mem_filter.mpr ⟨mem_univ _, _, h⟩)⟩

theorem Chosen.no_improve (h : Chosen v C W s P A)
    {P' : Finset I} {B : I → Finset G} (hb : Qualified v C W s P' B)
    (gain : ∀ i, i ≠ s → value v i (A i) ≤ value v i (B i))
    {j : I} (hj : j ≠ s) (hgt : value v j (A j) < value v j (B j)) : False :=
  (h.maximal hb).not_gt (sum_lt_sum (fun i hi => gain i (mem_erase.mp hi).1)
    ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, hgt⟩)

def edge (v : I → G → ℝ) (s : I) (A : I → Finset G) (i j : I) : Prop :=
  i ≠ s ∧ j ≠ s ∧ value v i (A i) < value v i (A j)

theorem Chosen.clear (h : Chosen v C W s P A) : Quartet.Clear (edge v s A) := by
  apply Quartet.clear_of_no_rotation
  intro σ hσ hh
  have hs : σ s = s := (hσ s).resolve_right (fun he => he.1 rfl)
  have hgain (i : I) (_hi : i ≠ s) : value v i (A i) ≤ value v i (A (σ i)) := by
    rcases hσ i with he | he
    · rw [he]
    · exact he.2.2.le
  obtain ⟨j, hj, _, hlt⟩ := hh
  exact h.no_improve (h.toQualified.permute σ hs hgain) hgain hj hlt

/-- The seed comes from the old triple holder, or any active row in
the all-pair shape. All subsequently occupied rows still pay the old W. -/
theorem choose [Fintype G] [DecidableEq G] (u : PaidThree v C P W)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ a : OwnerMap I G, IsEFX v a) :
    ∃ s ∈ P, ∃ P' A, Chosen v C W s P' A ∧ Quartet.Clear (edge v s A) := by
  obtain ⟨s, hs, hp⟩ := hole_exists u h8 no
  obtain ⟨_, start, _, _⟩ := release u hv h8 hs hp
  obtain ⟨P', A, h⟩ := maximise start
  exact ⟨s, hs, P', A, h, h.clear⟩

#print axioms hole_exists
#print axioms release
#print axioms Chosen.clear
#print axioms choose
end EFXNPlusFive.FreeHole
