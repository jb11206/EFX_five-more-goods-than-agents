import EFXNPlusFive.CrossCore

/-!
# Compatibility classes for a two-hole matching

Two rows are parallel if a one-deficient proper set avoids them both.
Submodularity proves transitivity. Exactly the non-parallel rows can
be reserved simultaneously. In the two-class case each class is
one short and their actual pure labels are disjoint.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching

variable {I G : Type*} [DecidableEq G] {R H : I → Finset G} {X Y Z : Finset I} {i j u : I}

def Parallel (R : I → Finset G) (X : Finset I) (i j : I) : Prop :=
  ∃ Y ⊆ X, i ∉ Y ∧ j ∉ Y ∧ Y.card = (Y.biUnion R).card + 1

theorem Parallel.symm (h : Parallel R X i j) : Parallel R X j i := by
  obtain ⟨Y, hy, hi, hj, he⟩ := h
  exact ⟨Y, hy, hj, hi, he⟩

theorem TwoCore.enlarge (a : TwoCore H X)
    (h : ∀ i ∈ X, H i ⊆ R i) (full : X.biUnion R ⊆ X.biUnion H) :
    TwoCore R X := by
  have sub (Y : Finset I) (hy : Y ⊆ X) : Y.biUnion H ⊆ Y.biUnion R := by
    intro g hg
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp hg
    exact mem_biUnion.mpr ⟨i, hi, h _ (hy hi) he⟩
  refine ⟨by rw [Subset.antisymm full (sub X Subset.rfl), a.count], ?_⟩
  intro Y hy
  exact (a.proper _ hy).trans (Nat.add_le_add_right (card_le_card (sub Y hy.1)) _)

variable [DecidableEq I]

theorem TwoCore.self (a : TwoCore R X) (hi : i ∈ X) : Parallel R X i i := by
  have h₁ := a.proper _ (erase_ssubset hi)
  have h₂ := card_le_card (biUnion_subset_biUnion_of_subset_left R (erase_subset i X))
  have h₃ := card_erase_add_one hi
  have h₄ := a.count
  exact ⟨X.erase i, erase_subset _ _, notMem_erase _ _, notMem_erase _ _, by omega⟩

theorem TwoCore.inter (a : TwoCore R X) (hi : i ∈ X)
    (hy : Y ⊆ X) (hy' : i ∉ Y) (hey : Y.card = (Y.biUnion R).card + 1)
    (hz : Z ⊆ X) (hz' : i ∉ Z) (hez : Z.card = (Z.biUnion R).card + 1) :
    (Y ∩ Z).card = ((Y ∩ Z).biUnion R).card + 1 := by
  have hu : Y ∪ Z ⊂ X := ssubset_of_subset_of_ne (union_subset hy hz)
    (fun h => (mem_union.mp (h.symm ▸ hi)).elim hy' hz')
  have hp : Y ∩ Z ⊂ X := ssubset_of_subset_of_ne (inter_subset_left.trans hy)
    (fun h => hy' (mem_inter.mp (h.symm ▸ hi)).1)
  have h₁ := a.proper _ hu
  have h₂ := a.proper _ hp
  have h₃ := neighbour_submodular R Y Z
  have h₄ := card_union_add_card_inter Y Z
  omega

theorem TwoCore.trans (a : TwoCore R X) (hj : j ∈ X)
    (hij : Parallel R X i j) (hju : Parallel R X j u) :
    Parallel R X i u := by
  obtain ⟨Y, hy, hi, hjy, hey⟩ := hij
  obtain ⟨Z, hz, hjz, hu, hez⟩ := hju
  exact ⟨Y ∩ Z, inter_subset_left.trans hy, fun h => hi (mem_inter.mp h).1,
    fun h => hu (mem_inter.mp h).2, a.inter hj hy hjy hey hz hjz hez⟩

theorem TwoCore.reserve (a : TwoCore R X) (hi : i ∈ X) (hj : j ∈ X)
    (sep : ¬Parallel R X i j) :
    i ≠ j ∧ Seats R ((X.erase i).erase j) (X.biUnion R) := by
  have ne : i ≠ j := fun h => sep (h ▸ a.self hi)
  have sub : (X.erase i).erase j ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨ne, MatchOn.seats ((hall_iff_matchOn _ _).mp ?_)
    (biUnion_subset_biUnion_of_subset_left _ sub) ?_⟩
  · intro Y hy
    have hiY : i ∉ Y := fun h => notMem_erase _ _ (mem_of_mem_erase (hy h))
    have hjY : j ∉ Y := fun h => notMem_erase _ _ (hy h)
    have hs := hy.trans sub
    have bound := a.proper _ (ssubset_of_subset_of_ne hs (fun h => hiY (h.symm ▸ hi)))
    by_contra h
    exact sep ⟨Y, hs, hiY, hjY, by omega⟩
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, hj⟩), card_erase_of_mem hi, a.count]
  omega

theorem not_parallel_of_seats (hs : MatchOn R ((X.erase i).erase j)) :
    ¬ Parallel R X i j := by
  rintro ⟨Y, hy, hi, hj, he⟩
  have := hs.hall _ (subset_erase.mpr ⟨subset_erase.mpr ⟨hy, hi⟩, hj⟩)
  omega

theorem not_parallel_of_low
    (h : ∀ i ∈ X, H i ⊆ R i)
    (hs : Seats H ((X.erase i).erase j) (X.biUnion H)) : ¬ Parallel R X i j := by
  obtain ⟨f, hf, he, _⟩ := hs
  exact not_parallel_of_seats ⟨f, hf, fun k =>
    h _ (mem_of_mem_erase (mem_of_mem_erase k.2)) (he k)⟩

noncomputable def cohort (R : I → Finset G) (X : Finset I) (i : I) : Finset I := by
  classical
  exact X.filter (Parallel R X i)

omit [DecidableEq I] in
@[simp] theorem mem_cohort : j ∈ cohort R X i ↔ j ∈ X ∧ Parallel R X i j := by
  classical
  simp [cohort]

theorem TwoCore.others (a : TwoCore R X) (hi : i ∈ X) :
    (X \ cohort R X i).card = ((X \ cohort R X i).biUnion R).card + 1 := by
  classical
  let all := X.powerset.filter fun Y => i ∉ Y ∧ Y.card = (Y.biUnion R).card + 1
  obtain ⟨Y, hy, hyi, _, hc⟩ := a.self hi
  obtain ⟨Z, hz, hmin⟩ := exists_min_image all Finset.card
    ⟨Y, mem_filter.mpr ⟨mem_powerset.mpr hy, hyi, hc⟩⟩
  obtain ⟨hs, hzi, hcz⟩ := mem_filter.mp hz
  have hZ := mem_powerset.mp hs
  have he : X \ cohort R X i = Z := by
    ext j
    constructor
    · intro hj
      obtain ⟨hjX, hjC⟩ := mem_sdiff.mp hj
      exact by_contra fun hn => hjC (mem_cohort.mpr ⟨hjX, Z, hZ, hzi, hn, hcz⟩)
    · intro hj
      refine mem_sdiff.mpr ⟨hZ hj, ?_⟩
      intro hm
      obtain ⟨Y', hY, hY', hyj, heY⟩ := (mem_cohort.mp hm).2
      have hlt : Z ∩ Y' ⊂ Z := ssubset_of_subset_of_ne inter_subset_left
        (fun h => hyj (mem_inter.mp (h.symm ▸ hj)).2)
      exact (card_lt_card hlt).not_ge (hmin (Z ∩ Y') (mem_filter.mpr
        ⟨mem_powerset.mpr (inter_subset_left.trans hZ), fun h => hzi (mem_inter.mp h).1,
          a.inter hi hZ hzi hcz hY hY' heY⟩))
  rwa [he]

/-- The two-class split is a physical partition of rows and pure goods. -/
structure Duet (R : I → Finset G) (X : Finset I) (i j : I) : Prop where
  first : i ∈ X
  second : j ∈ X
  apart : ¬ Parallel R X i j
  all : ∀ h ∈ X, Parallel R X i h ∨ Parallel R X j h

omit [DecidableEq I] in
theorem Duet.flip (d : Duet R X i j) : Duet R X j i :=
  ⟨d.second, d.first, fun h => d.apart h.symm, fun _ h => (d.all _ h).symm⟩

theorem Duet.right (d : Duet R X i j) (a : TwoCore R X) (hu : u ∈ X) :
    Parallel R X j u ↔ ¬ Parallel R X i u :=
  ⟨fun hju hiu => d.apart (a.trans hu hiu hju.symm),
    fun hiu => (d.all _ hu).resolve_left hiu⟩

theorem Duet.complement (d : Duet R X i j) (a : TwoCore R X) :
    X \ cohort R X i = cohort R X j := by
  ext u
  rw [mem_sdiff, mem_cohort, mem_cohort]
  by_cases hu : u ∈ X
  · simp [hu, d.right a hu]
  · simp [hu]

theorem Duet.size (d : Duet R X i j) (a : TwoCore R X) :
    (cohort R X i).card = ((cohort R X i).biUnion R).card + 1 := by
  rw [← d.flip.complement a]
  exact a.others d.second

theorem Duet.join (d : Duet R X i j) : cohort R X i ∪ cohort R X j = X := by
  ext u
  rw [mem_union, mem_cohort, mem_cohort]
  exact ⟨fun h => h.elim And.left And.left, fun h => (d.all _ h).imp (And.intro h) (And.intro h)⟩

theorem Duet.disjoint (d : Duet R X i j) (a : TwoCore R X) :
    Disjoint (cohort R X i) (cohort R X j) := by
  rw [← d.complement a]
  exact disjoint_sdiff

theorem Duet.labels (d : Duet R X i j) (a : TwoCore R X) :
    Disjoint ((cohort R X i).biUnion R) ((cohort R X j).biUnion R) := by
  have h₁ := card_union_add_card_inter ((cohort R X i).biUnion R) ((cohort R X j).biUnion R)
  rw [← union_biUnion, d.join] at h₁
  have h₂ := card_union_of_disjoint (d.disjoint a)
  rw [d.join, d.size a, d.flip.size a] at h₂
  have h₃ := a.count
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  omega

theorem Duet.no_cross (d : Duet R X i j) (a : TwoCore R X)
    {r s : I} {g : G} (hr : r ∈ X) (hs : s ∈ X)
    (hgr : g ∈ R r) (hgs : g ∈ R s) : Parallel R X r s := by
  rcases d.all r hr with hi | hi <;> rcases d.all s hs with hj | hj
  · exact a.trans d.first hi.symm hj
  · exact (disjoint_left.mp (d.labels a)
      (mem_biUnion.mpr ⟨r, mem_cohort.mpr ⟨hr, hi⟩, hgr⟩)
      (mem_biUnion.mpr ⟨s, mem_cohort.mpr ⟨hs, hj⟩, hgs⟩)).elim
  · exact (disjoint_left.mp (d.labels a)
      (mem_biUnion.mpr ⟨s, mem_cohort.mpr ⟨hs, hj⟩, hgs⟩)
      (mem_biUnion.mpr ⟨r, mem_cohort.mpr ⟨hr, hi⟩, hgr⟩)).elim
  · exact a.trans d.second hi.symm hj

/-- The same opposite-class reservation is valid at a higher bill
if every high-price row can still be exposed somewhere. -/
theorem Duet.high (d : Duet R X i j) (a : TwoCore R X) (b : TwoCore H X)
    (sub : ∀ u ∈ X, H u ⊆ R u)
    {r s : I} (hr : r ∈ X) (hs : s ∈ X) (sep : ¬ Parallel R X r s) :
    ¬ Parallel H X r s := by
  rintro ⟨Y, hy, hn, hn', hc⟩
  have hpart : Y = (Y ∩ cohort R X i) ∪ (Y ∩ cohort R X j) := by
    rw [← inter_union_distrib_left, d.join, inter_eq_left.mpr hy]
  have side (x y : I) (e : Duet R X x y) :
      (Y ∩ cohort R X x).card ≤ ((Y ∩ cohort R X x).biUnion H).card := by
    let A := Y ∩ cohort R X x
    let B := cohort R X y
    have hAB : Disjoint A B := (e.disjoint a).mono_left inter_subset_right
    have hsub : A ∪ B ⊆ X := union_subset (inter_subset_left.trans hy)
      (fun _ h => (mem_cohort.mp h).1)
    have hlt : A ∪ B ⊂ X := by
      apply ssubset_of_subset_of_ne hsub
      intro he
      have hrr := (mem_union.mp (show r ∈ A ∪ B from he.symm ▸ hr)).resolve_left
        (fun h => hn (mem_inter.mp h).1)
      have hss := (mem_union.mp (show s ∈ A ∪ B from he.symm ▸ hs)).resolve_left
        (fun h => hn' (mem_inter.mp h).1)
      exact sep (a.trans e.second (mem_cohort.mp hrr).2.symm (mem_cohort.mp hss).2)
    have hbound := b.proper _ hlt
    rw [card_union_of_disjoint hAB, union_biUnion] at hbound
    have hcov : B.biUnion H ⊆ B.biUnion R := by
      intro g hg
      obtain ⟨u, hu, he⟩ := mem_biUnion.mp hg
      exact mem_biUnion.mpr ⟨u, hu, sub _ (mem_cohort.mp hu).1 he⟩
    have hle := card_union_le (A.biUnion H) (B.biUnion H)
    have hle' := card_le_card hcov
    have heq : B.card = (B.biUnion R).card + 1 := e.flip.size a
    change A.card ≤ (A.biUnion H).card
    omega
  have lift (x : I) : (Y ∩ cohort R X x).biUnion H ⊆ (cohort R X x).biUnion R := by
    intro g hg
    obtain ⟨u, hu, he⟩ := mem_biUnion.mp hg
    obtain ⟨hY, hx⟩ := mem_inter.mp hu
    exact mem_biUnion.mpr ⟨u, hx, sub _ (hy hY) he⟩
  have hd := (d.labels a).mono (lift i) (lift j)
  have hle := card_union_le (Y ∩ cohort R X i) (Y ∩ cohort R X j)
  rw [← hpart] at hle
  have hs₁ := side i j d
  have hs₂ := side j i d.flip
  have he := card_union_of_disjoint hd
  rw [← union_biUnion, ← hpart] at he
  omega

#print axioms TwoCore.reserve
#print axioms Duet.no_cross
#print axioms Duet.high
end EFXNPlusFive.FreeHole
