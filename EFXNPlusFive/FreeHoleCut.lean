import EFXNPlusFive.FreeHole

/-!
# A closed side with three active packet indices

The alternating search can start at an unmatched quartet or at one
of two unmatched/replaceable triples. The physical inventory on the
failed side is common: both the vacancy and exactly one other active
index lie there, and its singletons exhaust the pure neighbourhood.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour

variable {I G : Type*} {v : I → G → ℝ} {C : Finset G} {P E Z : Finset I}
  {A : I → Finset G} {s : I} {N : I → Finset I} {f : I → G}

structure Active (C : Finset G) (E : Finset I) (A : I → Finset G) : Prop where
  three : E.card = 3
  inside : ∀ i ∈ E, A i ⊆ C
  bare : ∀ i ∉ E, ∃ g, g ∉ C ∧ A i = {g}
  cover : ∀ g, ∃ i, g ∈ A i
  unique : ∀ i j g, g ∈ A i → g ∈ A j → i = j

theorem Inventory.active [DecidableEq I] (a : Inventory C s P A) :
    Active C (insert s P) A := by
  refine ⟨by rw [card_insert_of_notMem a.hole, a.two], ?_, ?_, a.cover, a.unique⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact a.quartet.2
    · exact (a.pair i hi).2
  · intro i hi
    exact a.bare i (fun he => hi (he.symm ▸ mem_insert_self _ _))
      (fun hm => hi (mem_insert_of_mem hm))

theorem Active.index (a : Active C E A) {i : I} {g : G} (hg : g ∈ A i) :
    g ∈ C ↔ i ∈ E := by
  refine ⟨?_, fun hi => a.inside _ hi hg⟩
  intro hc
  by_contra hn
  obtain ⟨q, hq, he⟩ := a.bare i hn
  rw [he, mem_singleton] at hg
  exact hq (hg ▸ hc)

theorem Active.disjoint (a : Active C E A) (X : Finset I) :
    (↑X : Set I).PairwiseDisjoint A :=
  fun _ _ _ _ hij => disjoint_left.mpr fun {_} hi hj => hij (a.unique _ _ _ hi hj)

section Matching
variable [Fintype I] [DecidableEq I]

structure Side (N : I → Finset I) (s : I) (Z : Finset I) : Prop where
  proper : Z ≠ univ
  hole : s ∈ Z
  exact : Z.biUnion N = Z.erase s
  release : ∀ e, e ∉ Z.erase s →
    Seats N (univ \ Z) ((univ \ Z.erase s).erase e)

theorem side_of_failure (self : ∀ i, i ≠ s → i ∈ N i)
    (hw : ∃ i, s ∈ N i) (hfail : ¬ Seats N univ univ) :
    ∃ Z, Side N s Z := by
  have hstart : Seats N (univ.erase s) (univ.erase s) :=
    ⟨Subtype.val, Subtype.val_injective, fun i => self i.1 (mem_erase.mp i.2).1, by simp⟩
  obtain ⟨Z, _, hs, hout, hcard, _, hrel⟩ :=
    vacancy_cut (mem_univ s) (mem_univ s) (subset_univ _) hstart hfail
  have heq : Z.erase s = Z.biUnion N := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨hne, hiz⟩ := mem_erase.mp hi
      exact mem_biUnion.mpr ⟨i, hiz, self i hne⟩
    · have := card_erase_add_one hs
      omega
  refine ⟨Z, ?_, hs, heq.symm, ?_⟩
  · intro he
    obtain ⟨i, hi⟩ := hw
    exact hout (mem_biUnion.mpr ⟨i, by rw [he]; exact mem_univ _, hi⟩)
  · intro e he
    rw [heq] at he ⊢
    exact hrel e (mem_sdiff.mpr ⟨mem_univ _, he⟩)

theorem Side.misses (cut : Side N s Z) {i : I} (hi : i ∈ Z) {j : I}
    (hj : j ∉ Z.erase s) : j ∉ N i :=
  fun hm => hj (cut.exact ▸ mem_biUnion.mpr ⟨i, hi, hm⟩)

/-- A second possible omitted packet cannot be on the failed side. -/
theorem Side.second (cut : Side N s Z) {r : I}
    (hm : Seats N (univ.erase s) (univ.erase r)) : r ∉ Z.erase s := by
  obtain ⟨T, ht, hs⟩ := hm.restrict (erase_subset_erase s (subset_univ Z))
  have hsub : T ⊆ Z.erase s := by
    rw [← cut.exact]
    exact hs.packets_subset.trans
      (biUnion_subset_biUnion_of_subset_left N (erase_subset s Z))
  have he := eq_of_subset_of_card_le hsub hs.card_eq.le
  rw [← he]
  exact fun h => notMem_erase _ _ (ht h)

theorem Active.fails [Fintype G] [DecidableEq G] (a : Active C E A)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (hguard : ∀ i j, j ∈ N i → ∀ k g, g ∈ A k → value v i ((A k).erase g) ≤ value v i (A j)) :
    ¬ Seats N univ univ := by
  rintro ⟨p, hp, he, him⟩
  let b (i : I) := p ⟨i, mem_univ _⟩
  have hinj : Function.Injective b := fun _ _ h => congrArg Subtype.val (hp h)
  have hsur : Function.Surjective b := Finite.injective_iff_surjective.mp hinj
  apply no
  apply exists_efx_of_bundles v (fun i => A (b i))
  · intro g
    obtain ⟨j, hj⟩ := a.cover g
    obtain ⟨i, rfl⟩ := hsur j
    exact ⟨i, hj⟩
  · exact fun i j g hi hj => hinj (a.unique _ _ g hi hj)
  · exact fun i j g hg => hguard i (b i) (he ⟨i, mem_univ _⟩) (b j) g hg

end Matching


variable [Fintype G] [DecidableEq G] [DecidableEq I]

/-- The closed set's singleton packets are exactly the eligible pure labels. -/
theorem Active.internal (a : Active C E A) (hs : s ∈ E)
    (hpaid : ∀ i, i ≠ s → ∀ g ∈ C, v i g ≤ value v i (A i))
    (hclosed : ∀ i ∈ Z, ∀ j, (∀ g ∈ C, v i g ≤ value v i (A j)) → j ∈ Z.erase s) :
    (Z \ E).biUnion A = Z.biUnion (eligible v C) ∧
      (Z \ E).card = (Z.biUnion (eligible v C)).card := by
  have hu : (Z \ E).biUnion A = Z.biUnion (eligible v C) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hiz, hie⟩ := mem_sdiff.mp hi
      obtain ⟨q, hq, he⟩ := a.bare i hie
      rw [he, mem_singleton] at hxi
      subst x
      refine mem_biUnion.mpr ⟨i, hiz, mem_eligible.mpr ⟨hq, fun g hg => ?_⟩⟩
      simpa [value, he] using hpaid i (fun he => hie (he.symm ▸ hs)) g hg
    · intro hx
      obtain ⟨i, hi, he⟩ := mem_biUnion.mp hx
      obtain ⟨hxc, hprice⟩ := mem_eligible.mp he
      obtain ⟨j, hj⟩ := a.cover x
      have hn : j ∉ E := fun h => hxc ((a.index hj).2 h)
      obtain ⟨q, _, hb⟩ := a.bare j hn
      have hxb : A j = {x} := by
        rw [hb, mem_singleton] at hj
        rw [hj, hb]
      have hz := hclosed i hi j (fun g hg => by simpa [hxb, value] using hprice g hg)
      exact mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨(mem_erase.mp hz).2, hn⟩, hj⟩
  refine ⟨hu, ?_⟩
  rw [← hu, card_biUnion (a.disjoint _), sum_eq_card_nsmul (b := 1)]
  · simp
  · intro i hi
    obtain ⟨q, _, he⟩ := a.bare i (mem_sdiff.mp hi).2
    rw [he, card_singleton]

omit [Fintype G] [DecidableEq G] in
theorem Active.top_index (a : Active C E A) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hclosed : ∀ i ∈ Z, ∀ j, (∀ g ∈ C, v i g ≤ value v i (A j)) → j ∈ Z.erase s)
    {i : I} (hi : i ∈ Z) :
    ∃ r ∈ Z.erase s, r ∈ E ∧ f i ∈ A r := by
  obtain ⟨r, hr⟩ := a.cover (f i)
  exact ⟨r, hclosed i hi r (fun g hg =>
    (ht i g hg).trans (single_le_sum (fun x _ => hv i x) hr)), (a.index hr).1 (hf i), hr⟩

/-- The failed side has two holes including s; the second active index
contains all chosen top labels there. Exactly one active index is outside. -/
theorem Active.split (a : Active C E A) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hs : s ∈ E) (hsz : s ∈ Z)
    (hpaid : ∀ i, i ≠ s → ∀ g ∈ C, v i g ≤ value v i (A i))
    (hclosed : ∀ i ∈ Z, ∀ j, (∀ g ∈ C, v i g ≤ value v i (A j)) → j ∈ Z.erase s)
    (hcap : Z.card ≤ (Z.biUnion (eligible v C)).card + 2) :
    Z.card = (Z.biUnion (eligible v C)).card + 2 ∧
      ∃ r ∈ Z.erase s, r ∈ E ∧ Z ∩ E = {s,r} ∧ Z.image f ⊆ A r ∧ ∃ e ∈ E, e ∉ Z := by
  obtain ⟨r, hr, hre, _⟩ := a.top_index hv hf ht hclosed hsz
  obtain ⟨hrs, hrz⟩ := mem_erase.mp hr
  have hsub : ({s,r} : Finset I) ⊆ Z ∩ E :=
    insert_subset (mem_inter.mpr ⟨hsz, hs⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hrz, hre⟩))
  have hc := card_sdiff_add_card_inter Z E
  rw [(a.internal hs hpaid hclosed).2] at hc
  have h12 := card_le_card hsub
  rw [card_pair (Ne.symm hrs)] at h12
  have he : Z ∩ E = {s,r} := (eq_of_subset_of_card_le hsub
    (by rw [card_pair (Ne.symm hrs)]; omega)).symm
  refine ⟨by omega, r, hr, hre, he, ?_, ?_⟩
  · apply image_subset_iff.mpr
    intro i hi
    obtain ⟨j, hj, hje, hfj⟩ := a.top_index hv hf ht hclosed hi
    have hmem : j ∈ Z ∩ E := mem_inter.mpr ⟨(mem_erase.mp hj).2, hje⟩
    rw [he, mem_insert, mem_singleton] at hmem
    rwa [← hmem.resolve_left (mem_erase.mp hj).1]
  · by_contra hn
    have hsub' : E ⊆ Z ∩ E := fun j hj =>
      mem_inter.mpr ⟨by_contra (fun h => hn ⟨j, hj, h⟩), hj⟩
    have := card_le_card hsub'
    rw [a.three] at this
    omega

#print axioms side_of_failure
#print axioms Side.second
#print axioms Active.split
end EFXNPlusFive.FreeHole
