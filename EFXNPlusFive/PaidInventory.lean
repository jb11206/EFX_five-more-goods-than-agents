import EFXNPlusFive.Core
import EFXNPlusFive.Matching
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Physical inventory at the paid four-pair entrance

The spare is *derived*, not specified as a distinguished unused label.
The outside labels have actual singleton owners. All accounting works
at arbitrary prices; literal EFX needs only nonnegativity.
-/

namespace EFXNPlusFive
open Finset

variable {I G : Type*}

/-- Four active pairs and every outside atom seated singly, with each row
paid at least its own value of every active atom. No spare is postulated. -/
structure PaidFour (v : I → G → ℝ) (C : Finset G) (P : Finset I)
    (B : I → Finset G) : Prop where
  four : P.card = 4
  pair : ∀ i ∈ P, (B i).card = 2 ∧ B i ⊆ C
  bare : ∀ i ∉ P, ∃ g, g ∉ C ∧ B i = {g}
  outside : ∀ g ∉ C, ∃ i, g ∈ B i
  unique : ∀ i j g, g ∈ B i → g ∈ B j → i = j
  paid : ∀ i g, g ∈ C → v i g ≤ value v i (B i)

namespace PaidFour

variable {v : I → G → ℝ} {C : Finset G} {P : Finset I} {B : I → Finset G}
  (h : PaidFour v C P B)

include h

theorem mem_active_iff {i : I} {g : G} (hg : g ∈ B i) : g ∈ C ↔ i ∈ P := by
  constructor
  · intro hc
    by_contra hi
    obtain ⟨q, hq, heq⟩ := h.bare i hi
    rw [heq, mem_singleton] at hg
    exact hq (hg ▸ hc)
  · exact fun hi => (h.pair i hi).2 hg

/-- Singleton ownership is on physical labels, not prices. -/
theorem outside_owner : ∀ g ∉ C, ∃! i, i ∉ P ∧ B i = {g} := by
  intro g hg
  obtain ⟨i, hi⟩ := h.outside g hg
  have hn : i ∉ P := fun hp => hg ((h.mem_active_iff hi).2 hp)
  obtain ⟨q, _, heq⟩ := h.bare i hn
  refine ⟨i, ⟨hn, ?_⟩, fun j hj => h.unique j i g ?_ hi⟩
  · rw [heq, mem_singleton] at hi
    rw [hi, heq]
  · rw [hj.2]
    exact mem_singleton_self g

/-- This is the shape constraint needed for the paid perturbation. -/
theorem shape (i : I) : (∃ q, q ∉ C ∧ B i = {q}) ∨ 2 ≤ (B i).card := by
  by_cases hi : i ∈ P
  · exact Or.inr (h.pair i hi).1.ge
  · exact Or.inl (h.bare i hi)

/-- Actual deletions, including deletion of a zero-valued atom. -/
theorem literalEFX [DecidableEq G] (hv : ∀ i g, 0 ≤ v i g) : LiteralEFX v B := by
  intro i j g hg
  by_cases hj : j ∈ P
  · have hc : ((B j).erase g).card = 1 := by
      rw [card_erase_of_mem hg, (h.pair j hj).1]
    obtain ⟨x, hx⟩ := card_eq_one.mp hc
    have hxj : x ∈ B j := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self x)
    rw [hx]
    simpa [value] using h.paid i x ((h.pair j hj).2 hxj)
  · obtain ⟨q, _, hq⟩ := h.bare j hj
    rw [hq, mem_singleton] at hg
    have hb : 0 ≤ value v i (B i) := sum_nonneg fun x _ => hv i x
    simpa [hq, hg, value] using hb

theorem packet_disjoint (X : Finset I) : (↑X : Set I).PairwiseDisjoint B := by
  intro i _ j _ hij
  exact disjoint_left.mpr fun {g} hi hj => hij (h.unique i j g hi hj)

theorem pair_union_subset [DecidableEq G] : P.biUnion B ⊆ C :=
  biUnion_subset_iff_forall_subset.mpr fun i hi => (h.pair i hi).2

theorem card_pairs [DecidableEq G] : (P.biUnion B).card = 8 := by
  rw [card_biUnion (h.packet_disjoint P),
    sum_eq_card_nsmul (b := 2) (fun i hi => (h.pair i hi).1), h.four]
  rfl

theorem outside_labels [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] :
    (univ \ P).biUnion B = univ \ C := by
  ext g
  constructor
  · intro hg
    obtain ⟨i, hi, hgi⟩ := mem_biUnion.mp hg
    exact mem_sdiff.mpr ⟨mem_univ g, fun hc => (mem_sdiff.mp hi).2 ((h.mem_active_iff hgi).1 hc)⟩
  · intro hg
    obtain ⟨i, ⟨hi, heq⟩, _⟩ := h.outside_owner g (mem_sdiff.mp hg).2
    exact mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩, heq.symm ▸ mem_singleton_self g⟩

theorem card_singletons [Fintype I] [Fintype G] [DecidableEq G] :
    (univ \ C).card + 4 = Fintype.card I := by
  classical
  have hc (i : I) (hi : i ∈ univ \ P) : (B i).card = 1 := by
    obtain ⟨q, _, heq⟩ := h.bare i (mem_sdiff.mp hi).2
    rw [heq, card_singleton]
  rw [← h.outside_labels, card_biUnion (h.packet_disjoint _), sum_eq_card_nsmul hc]
  simpa [h.four] using card_sdiff_add_card_eq_card (subset_univ P)

theorem card_active [Fintype I] [Fintype G] [DecidableEq G]
    (hex : Fintype.card G = Fintype.card I + 5) : C.card = 9 := by
  have hc := card_sdiff_add_card_eq_card (subset_univ C)
  rw [card_univ] at hc
  have hb := h.card_singletons
  omega

theorem spare_iff [DecidableEq G] (g : G) :
    g ∈ C \ P.biUnion B ↔ ∀ i, g ∉ B i := by
  constructor
  · intro hg i hi
    obtain ⟨hc, hn⟩ := mem_sdiff.mp hg
    exact hn (mem_biUnion.mpr ⟨i, (h.mem_active_iff hi).1 hc, hi⟩)
  · intro hn
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · by_contra hc
      obtain ⟨i, hi⟩ := h.outside g hc
      exact hn i hi
    · intro hg
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hg
      exact hn i hi

theorem exists_spare [Fintype I] [Fintype G] [DecidableEq G]
    (hex : Fintype.card G = Fintype.card I + 5) :
    ∃! g, g ∈ C ∧ ∀ i, g ∉ B i := by
  have hc : (C \ P.biUnion B).card = 1 := by
    rw [card_sdiff_of_subset h.pair_union_subset, h.card_active hex, h.card_pairs]
  obtain ⟨g, hg⟩ := card_eq_one.mp hc
  have hm : g ∈ C \ P.biUnion B := by rw [hg]; exact mem_singleton_self g
  refine ⟨g, ⟨(mem_sdiff.mp hm).1, (h.spare_iff g).1 hm⟩, ?_⟩
  intro x hx
  have hm' := (h.spare_iff x).2 hx.2
  rwa [hg, mem_singleton] at hm'

theorem exists_unique_unassigned [Fintype I] [Fintype G] [DecidableEq G]
    (hex : Fintype.card G = Fintype.card I + 5) :
    ∃! g, ∀ i, g ∉ B i := by
  obtain ⟨g, hg, hu⟩ := h.exists_spare hex
  exact ⟨g, hg.2, fun x hx => hu x ⟨(mem_sdiff.mp ((h.spare_iff x).2 hx)).1, hx⟩⟩

/-- The original pure graph: a candidate single has to pay every active atom. -/
noncomputable def eligible [Fintype G] (v : I → G → ℝ) (C : Finset G) (i : I) : Finset G := by
  classical
  exact univ.filter fun x => x ∉ C ∧ ∀ t ∈ C, v i t ≤ v i x

omit h in
@[simp] theorem mem_eligible [Fintype G] {i : I} {x : G} :
    x ∈ eligible v C i ↔ x ∉ C ∧ ∀ t ∈ C, v i t ≤ v i x := by
  classical
  simp [eligible]

section Pure

variable [Fintype G] [DecidableEq G]

/-- The incumbent singleton holders in any block give an injective physical
matching with a known image, even if the block leaves other labels eligible. -/
theorem seats_on {X : Finset I} (hx : ∀ i ∈ X, i ∉ P) :
    Matching.Seats (eligible v C) X (X.biUnion B) := by
  classical
  have hw (i : ↥X) := h.bare i.1 (hx i.1 i.2)
  let f := fun i : ↥X => (hw i).choose
  have hq (i : ↥X) : f i ∉ C ∧ B i.1 = {f i} := (hw i).choose_spec
  have hf (i : ↥X) : f i ∈ B i.1 := by rw [(hq i).2]; exact mem_singleton_self _
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    exact Subtype.ext (h.unique i.1 j.1 (f i) (hf i) (hij.symm ▸ hf j))
  · intro i
    refine mem_eligible.mpr ⟨(hq i).1, ?_⟩
    intro t ht
    simpa only [(hq i).2, value, sum_singleton] using h.paid i.1 t ht
  · ext x
    constructor
    · intro hmem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      exact mem_biUnion.mpr ⟨i.1, i.2, hf i⟩
    · intro hmem
      obtain ⟨i, hi, hbi⟩ := mem_biUnion.mp hmem
      let j : ↥X := ⟨i, hi⟩
      have he : x ∈ B j.1 := hbi
      rw [(hq j).2, mem_singleton] at he
      exact mem_image.mpr ⟨j, mem_attach _ _, he.symm⟩

theorem seats [Fintype I] [DecidableEq I] :
    Matching.Seats (eligible v C) (univ \ P) (univ \ C) := by
  rw [← h.outside_labels]
  exact h.seats_on fun i hi => (mem_sdiff.mp hi).2

/-- A label excluded from D's pure neighbourhood is actually seated
outside D, with a real owner paying every C atom. -/
theorem exterior_owner (D : Finset I) {x : G} (hx : x ∉ C)
    (hex : x ∉ D.biUnion (eligible v C)) :
    ∃! i, i ∉ D ∧ i ∉ P ∧ B i = {x} ∧ x ∈ eligible v C i := by
  obtain ⟨i, ⟨hi, he⟩, hu⟩ := h.outside_owner x hx
  have he' : x ∈ eligible v C i :=
    mem_eligible.mpr ⟨hx, fun t ht => by simpa [he, value] using h.paid i t ht⟩
  have hni : i ∉ D := fun hi => hex (mem_biUnion.mpr ⟨i, hi, he'⟩)
  exact ⟨i, ⟨hni, hi, he, he'⟩, fun j hj => hu j ⟨hj.2.1, hj.2.2.1⟩⟩

theorem defect_bound [DecidableEq I] (D : Finset I) :
    D.card ≤ (D.biUnion (eligible v C)).card + (D ∩ P).card := by
  have hs := h.seats_on (X := D \ P) fun _ hi => (mem_sdiff.mp hi).2
  have hn := hs.matchOn.card_le.trans
    (card_le_card (biUnion_subset_biUnion_of_subset_left (eligible v C)
      (show D \ P ⊆ D from sdiff_subset)))
  have hcard := card_sdiff_add_card_inter D P
  omega

theorem defect_four (D : Finset I) :
    D.card ≤ (D.biUnion (eligible v C)).card + 4 := by
  classical
  exact (h.defect_bound D).trans (Nat.add_le_add_left (by
    rw [← h.four]; exact card_le_card inter_subset_right) _)

/-- Equality forces all four paired holders and the full pure image into D. -/
theorem saturated [DecidableEq I] {D : Finset I}
    (hd : D.card = (D.biUnion (eligible v C)).card + 4) :
    P ⊆ D ∧ (D \ P).biUnion B = D.biUnion (eligible v C) := by
  have hc := h.defect_bound D
  have hp : (D ∩ P).card ≤ 4 := by rw [← h.four]; exact card_le_card inter_subset_right
  have he : D ∩ P = P := eq_of_subset_of_card_le inter_subset_right (by rw [h.four]; omega)
  have hs := h.seats_on (X := D \ P) fun _ hi => (mem_sdiff.mp hi).2
  have hu := hs.packets_subset.trans
    (biUnion_subset_biUnion_of_subset_left (eligible v C) sdiff_subset)
  refine ⟨fun i hi => (mem_inter.mp (show i ∈ D ∩ P by rwa [he])).1,
    eq_of_subset_of_card_le hu ?_⟩
  have hcard := card_sdiff_add_card_inter D P
  rw [← hs.card_eq]
  omega

end Pure

/-- Releasing a designated paired seat leaves exactly its two labels and
the unique spare free. The released pair already buys all active atoms
at its old owner, who need not be one of the occupied rows. -/
theorem release [Fintype I] [Fintype G] [DecidableEq G]
    (hex : Fintype.card G = Fintype.card I + 5) {s : I} (hs : s ∈ P) :
    ∃ T : Finset G, T.card = 3 ∧ T ⊆ C ∧
      (∀ x, x ∈ T ↔ ∀ i, i ≠ s → x ∉ B i) ∧
      B s ⊆ T ∧ (B s).card = 2 ∧ ∀ t ∈ C, v s t ≤ value v s (B s) := by
  obtain ⟨x, ⟨hx, hfree⟩, hun⟩ := h.exists_spare hex
  refine ⟨insert x (B s), ?_, insert_subset hx (h.pair s hs).2, ?_,
    subset_insert _ _, (h.pair s hs).1, h.paid s⟩
  · rw [card_insert_of_notMem (hfree s), (h.pair s hs).1]
  · intro y
    constructor
    · intro hy i hi hmem
      rcases mem_insert.mp hy with rfl | hys
      · exact hfree i hmem
      · exact hi (h.unique i s _ hmem hys)
    · intro hn
      by_cases hy : y ∈ B s
      · exact mem_insert_of_mem hy
      have hall (i : I) : y ∉ B i := by
        by_cases hi : i = s
        · rwa [hi]
        · exact hn i hi
      exact mem_insert.mpr (Or.inl (hun _ ⟨(mem_sdiff.mp ((h.spare_iff y).2 hall)).1, hall⟩))

end PaidFour

#print axioms PaidFour.exists_spare
#print axioms PaidFour.exists_unique_unassigned
#print axioms PaidFour.literalEFX
#print axioms PaidFour.seats
#print axioms PaidFour.exterior_owner
#print axioms PaidFour.saturated
#print axioms PaidFour.release
end EFXNPlusFive
