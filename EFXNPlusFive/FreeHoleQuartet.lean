import EFXNPlusFive.FreeHoleCut

/-!
# The exposed quartet cannot survive

A failed menu matching has one ordinary pair left in the closed side.
The other ordinary pair can be released by the exterior matching. Keep
all interior pure labels and match the two active tickets, then pair them
with the two remaining atoms. This argument needs no ordering of prices.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops VacantMenu

variable {I G : Type*} [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {s r e : I} {A : I → Finset G}
  {P E Z R : Finset I} {f : I → G}

theorem Inventory.safe (a : Inventory C s P A) (hv : ∀ i g, 0 ≤ v i g)
    {i j : I} (h : Covers v C (A s) i (A j)) : Safe v C (A s) i (A j) := by
  by_cases hs : j = s
  · subst j
    exact ⟨h, fun _ _ hc => hc.2⟩
  by_cases hp : j ∈ P
  · exact safe_pair h (a.pair _ hp).1 fun _ _ hc x hx => hc.1 x ((a.pair _ hp).2 hx)
  obtain ⟨x, _, he⟩ := a.bare j hs hp
  rw [he] at h ⊢
  exact safe_singleton hv h

variable [Fintype I] [Fintype G]

/-- Put the newly filled stock and the complementary physical packets
back together, with both sides buying every head of the same quartet. -/
theorem Inventory.glue (a : Inventory C s P A) (hv : ∀ i g, 0 ≤ v i g)
    (hin : Filled v C (A s) Z (R.biUnion A))
    (hout : Seats (slots v C s A) (univ \ Z) (univ \ R)) :
    ∃ m : OwnerMap I G, IsEFX v m := by
  obtain ⟨D, hd, hc, hu⟩ := hin
  obtain ⟨p, hp, he, him⟩ := hout
  have hpo (i : ↥(univ \ Z)) : p i ∉ R := by
    have hm : p i ∈ univ \ R := by rw [← him]; exact mem_image_of_mem _ (mem_attach _ _)
    exact (mem_sdiff.mp hm).2
  let X (i : I) := if hi : i ∈ Z then D ⟨i, hi⟩
    else A (p ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩)
  have hx (i : ↥Z) : X i.1 = D i := by simp [X, i.2]
  have hy (i : ↥(univ \ Z)) : X i.1 = A (p i) := by simp [X, (mem_sdiff.mp i.2).2]
  have hcross (i : ↥Z) (j : ↥(univ \ Z)) (g : G) (hi : g ∈ D i) (hj : g ∈ A (p j)) :
      False := by
    obtain ⟨q, hq, hqg⟩ := mem_biUnion.mp ((hc g).2 ⟨i, hi⟩)
    exact hpo j ((a.unique _ _ g hqg hj) ▸ hq)
  have hsafe (i : I) : Safe v C (A s) i (X i) := by
    unfold X
    split
    · exact hd _
    · exact a.safe hv ((mem_slots _ _).mp (he _))
  apply exists_efx_of_bundles v X
  · intro g
    obtain ⟨q, hq⟩ := a.cover g
    by_cases hm : q ∈ R
    · obtain ⟨i, hi⟩ := (hc g).1 (mem_biUnion.mpr ⟨q, hm, hq⟩)
      exact ⟨i.1, by rwa [hx]⟩
    · have hmem : q ∈ (univ \ Z).attach.image p := by
        rw [him]
        exact mem_sdiff.mpr ⟨mem_univ _, hm⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      exact ⟨i.1, by rwa [hy]⟩
  · intro i j g hi hj
    unfold X at hi hj
    split at hi <;> split at hj
    · exact congrArg Subtype.val (hu _ _ g hi hj)
    · exact (hcross _ _ g hi hj).elim
    · exact (hcross _ _ g hj hi).elim
    · exact congrArg Subtype.val (hp (a.unique _ _ g hi hj))
  · exact fun i j g hg => (hsafe j).2 i _ (hsafe i).1 g hg

omit [Fintype I] [Fintype G] in
theorem Inventory.slot_guard (a : Inventory C s P A) (hv : ∀ i g, 0 ≤ v i g)
    {i j : I} (h : Covers v C (A s) i (A j)) (k : I) (g : G) (hg : g ∈ A k) :
    value v i ((A k).erase g) ≤ value v i (A j) := by
  by_cases hk : k = s
  · subst k; exact h.2 g hg
  by_cases hp : k ∈ P
  · have hone : ((A k).erase g).card = 1 := by
      rw [card_erase_of_mem hg, (a.pair _ hp).1]
    obtain ⟨x, hx⟩ := card_eq_one.mp hone
    have hm : x ∈ A k := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _)
    simpa only [hx, value, sum_singleton] using h.1 _ ((a.pair _ hp).2 hm)
  obtain ⟨q, _, he⟩ := a.bare _ hk hp
  rw [he, mem_singleton] at hg
  rw [he, hg, erase_singleton]
  simpa [value] using value_nonnegative v hv i (A j)

theorem Inventory.side (a : Inventory C s P A) (hv : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ value v i (A s))
    (hpaid : ∀ i, i ≠ s → Covers v C (A s) i (A i)) :
    ∃ Z, Side (slots v C s A) s Z ∧
      ∀ i ∈ Z, ∀ D, (∀ g ∈ C, v i g ≤ value v i D) → Covers v C (A s) i D := by
  have hfail : ¬ Seats (slots v C s A) univ univ := a.active.fails no
    (fun i j hij => a.slot_guard hv ((mem_slots i j).mp hij))
  obtain ⟨q, hq⟩ := hw
  have hreach : s ∈ slots v C s A q := (mem_slots _ _).2
    ⟨hq, fun g _ => value_mono_of_nonnegative v hv q (erase_subset _ _)⟩
  obtain ⟨Z, h⟩ := side_of_failure
    (fun i hi => (mem_slots _ _).2 (hpaid i hi)) ⟨q, hreach⟩ hfail
  refine ⟨Z, h, ?_⟩
  intro i hi D hd
  have hsp : ¬ ∀ g ∈ C, v i g ≤ value v i (A s) := by
    intro hh
    exact h.misses hi (notMem_erase _ _) ((mem_slots i _).2
      ⟨hh, fun g _ => value_mono_of_nonnegative v hv i (erase_subset _ _)⟩)
  push Not at hsp
  obtain ⟨x, hx, hgt⟩ := hsp
  exact ⟨hd, fun g _ => (value_mono_of_nonnegative v hv i (erase_subset g _)).trans
    (hgt.le.trans (hd x hx))⟩


omit [Fintype I] in
theorem Active.pool (a : Active C E A) (hs : s ∈ E)
    (hpaid : ∀ i, i ≠ s → ∀ g ∈ C, v i g ≤ value v i (A i))
    (hclosed : ∀ i ∈ Z, ∀ j, (∀ g ∈ C, v i g ≤ value v i (A j)) → j ∈ Z.erase s)
    (hr : r ∈ Z.erase s) (he : e ∉ Z) (hee : e ∈ E)
    (hZ : Z ∩ E = {s,r}) (h2r : (A r).card = 2) (h2e : (A e).card = 2) :
    let L := (insert e (Z.erase s)).biUnion A
    let T := Z.biUnion (eligible v C)
    T ∪ A r ⊆ L ∧ L.card = T.card + 4 ∧ L \ T ⊆ C := by
  have hrest : (Z.erase s).erase r = Z \ E := by
    ext i
    rw [mem_erase, mem_erase, mem_sdiff]
    constructor
    · rintro ⟨hir, his, hiz⟩
      refine ⟨hiz, fun hie => ?_⟩
      have hm : i ∈ Z ∩ E := mem_inter.mpr ⟨hiz, hie⟩
      rw [hZ, mem_insert, mem_singleton] at hm
      exact hm.elim his hir
    · rintro ⟨hiz, hie⟩
      have hre : r ∈ E := (mem_inter.mp (show r ∈ Z ∩ E by rw [hZ]; simp)).2
      exact ⟨fun hi => hie (hi.symm ▸ hre), fun hi => hie (hi.symm ▸ hs), hiz⟩
  obtain ⟨hlabels, hcard⟩ := a.internal hs hpaid hclosed
  have hen : e ∉ Z.erase s := fun hm => he (mem_erase.mp hm).2
  dsimp only
  refine ⟨union_subset ?_ ?_, ?_, ?_⟩
  · rw [← hlabels, ← hrest]
    exact biUnion_subset_biUnion_of_subset_left A
      ((erase_subset _ _).trans (subset_insert _ _))
  · exact fun g hg => mem_biUnion.mpr ⟨r, mem_insert_of_mem hr, hg⟩
  · have hone (j : I) (hj : j ∈ Z \ E) : (A j).card = 1 := by
      obtain ⟨q, _, hb⟩ := a.bare j (mem_sdiff.mp hj).2
      rw [hb, card_singleton]
    rw [card_biUnion (a.disjoint _), sum_insert hen,
      ← add_sum_erase (Z.erase s) (fun j => (A j).card) hr, h2r, h2e,
      hrest, sum_eq_card_nsmul hone, hcard]
    simp
    omega
  · intro g hg
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hg
    obtain ⟨j, hj, hgj⟩ := mem_biUnion.mp hm
    apply (a.index hgj).2
    by_contra hjn
    rcases mem_insert.mp hj with rfl | hj
    · exact hjn hee
    · apply hn
      rw [← hlabels]
      exact mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨(mem_erase.mp hj).2, hjn⟩, hgj⟩

/-- Exposed quartet completion, uniform in the flexible and distinct-top
rank branches. All threshold tests concern the actual assigned packets. -/
theorem Inventory.complete (a : Inventory C s P A) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hproper : ∀ Z : Finset I, Z ≠ univ → Z.card ≤ (Z.biUnion (eligible v C)).card + 2)
    (haug : ∀ Z : Finset I, Z ≠ univ → MatchOn (withTop (eligible v C) f) Z)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ value v i (A s))
    (hpaid : ∀ i, i ≠ s → Covers v C (A s) i (A i)) :
    ∃ m : OwnerMap I G, IsEFX v m := by
  by_contra no
  obtain ⟨Z, side, hc⟩ := a.side hv no hw hpaid
  have hclosed (i : I) (hi : i ∈ Z) (j : I)
      (h : ∀ g ∈ C, v i g ≤ value v i (A j)) : j ∈ Z.erase s := by
    rw [← side.exact]
    exact mem_biUnion.mpr ⟨i, hi, (mem_slots _ _).2 (hc i hi _ h)⟩
  have hp (i : I) (hi : i ≠ s) := (hpaid i hi).1
  obtain ⟨hgap, r, hr, hre, hZ, htop, e, hee, he⟩ :=
    a.active.split hv hf ht (mem_insert_self _ _) side.hole hp hclosed (hproper Z side.proper)
  have hrp := (mem_insert.mp hre).resolve_left (mem_erase.mp hr).1
  have hep := (mem_insert.mp hee).resolve_left (fun hh => he (hh.symm ▸ side.hole))
  obtain ⟨hsub, hcount, hsafe⟩ := a.active.pool (mem_insert_self _ _) hp hclosed hr he hee hZ
    (a.pair _ hrp).1 (a.pair _ hep).1
  let T := Z.biUnion (eligible v C)
  have hdis : Disjoint T (A r) := by
    apply disjoint_left.mpr
    intro x hx hxr
    obtain ⟨j, _, he⟩ := mem_biUnion.mp hx
    exact (mem_eligible.mp he).1 ((a.pair _ hrp).2 hxr)
  have hm : Seats (withTop (eligible v C) f) Z (T ∪ A r) := by
    apply (haug Z side.proper).seats
    · rw [neighbours_withTop]
      exact union_subset subset_union_left (htop.trans subset_union_right)
    · rw [card_union_of_disjoint hdis, (a.pair _ hrp).1]
      exact hgap
  have hin : Filled v C (A s) Z ((insert e (Z.erase s)).biUnion A) := by
    apply pair_fill hv hf ht hm hsub _ subset_union_left _ hc
    · omega
    · intro j D hd g hg
      exact hd.1 g (hsafe hg)
  have hout := side.release e (fun hm => he (mem_erase.mp hm).2)
  have heq : univ \ insert e (Z.erase s) = (univ \ Z.erase s).erase e := by
    ext i
    simp
  apply no
  apply a.glue hv hin
  rwa [heq]

/-- Consequently the selected quartet has a triple strictly preferred
by a genuinely occupied row. -/
theorem Chosen.wanted (a : Chosen v C W s P A) (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hproper : ∀ Z : Finset I, Z ≠ univ → Z.card ≤ (Z.biUnion (eligible v C)).card + 2)
    (haug : ∀ Z : Finset I, Z ≠ univ → MatchOn (withTop (eligible v C) f) Z)
    (hw : ∀ i g, g ∈ C → v i g ≤ value v i (W i))
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) :
    ∃ i, i ≠ s ∧ ∃ g ∈ A s, value v i (A i) < value v i ((A s).erase g) := by
  by_contra hn
  apply no
  apply a.toInventory.complete hv hf ht hproper haug a.witness
  intro i hi
  exact ⟨fun g hg => (hw i g hg).trans (a.floor i hi), fun g hg =>
    le_of_not_gt (fun hl => hn ⟨i, hi, g, hg, hl⟩)⟩

#print axioms Inventory.glue
#print axioms Inventory.complete
#print axioms Chosen.wanted
end EFXNPlusFive.FreeHole
