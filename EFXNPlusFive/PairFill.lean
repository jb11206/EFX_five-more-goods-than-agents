import EFXNPlusFive.PacketMatching
import EFXNPlusFive.PaidInventory
import EFXNPlusFive.TwoTops

/-!
# Physical mates for the matched top atoms

Retain every eligible outside singleton in the given seating. Exactly the
other selected labels are active top atoms. Pair them bijectively with the
unused labels, without requiring any further eligibility of a mate.
-/

namespace EFXNPlusFive.VacantMenu
open Finset

variable {I G : Type*} [Fintype G] [DecidableEq G]
  {v : I → G → ℝ} {C W L P : Finset G} {Z : Finset I} {f : I → G}

theorem pair_fill (hv : ∀ i g, 0 ≤ v i g)
    (hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (hm : Matching.Seats (TwoTops.withTop (PaidFour.eligible v C) f) Z P)
    (hP : P ⊆ L)
    (hc : L.card + (Z.biUnion (PaidFour.eligible v C)).card = 2 * Z.card)
    (hpure : Z.biUnion (PaidFour.eligible v C) ⊆ P)
    (hsafe : ∀ j D, Covers v C W j D →
      ∀ x ∈ L \ Z.biUnion (PaidFour.eligible v C), v j x ≤ value v j D)
    (hcover : ∀ i ∈ Z, ∀ D, (∀ x ∈ C, v i x ≤ value v i D) → Covers v C W i D) :
    Filled v C W Z L := by
  classical
  let U := Z.biUnion (PaidFour.eligible v C)
  have hz : Z.card = P.card := hm.card_eq
  have hnum : (P \ U).card = (L \ P).card := by
    have h1 := card_sdiff_add_card_eq_card hpure
    have h2 := card_sdiff_add_card_eq_card hP
    unfold U
    omega
  let e : ↥(P \ U) ≃ ↥(L \ P) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hnum)
  let pack (p : G) : Finset G := if hp : p ∈ P \ U then {p, (e ⟨p, hp⟩).1} else {p}
  have hmem (x p : G) :
      x ∈ pack p ↔ x = p ∨ ∃ h : p ∈ P \ U, x = (e ⟨p, h⟩).1 := by
    by_cases hp : p ∈ P \ U
    · simp only [pack, dite_eq_left hp]
      simp [hp]
    · simp only [pack, dite_eq_right hp]
      simp [hp]
  have hmate (p : G) (hp : p ∈ P \ U) : (e ⟨p, hp⟩).1 ∉ P :=
    (mem_sdiff.mp (e ⟨p, hp⟩).2).2
  have hright (x : G) (hx : x ∈ L \ P) : ∃ p ∈ P, x ∈ pack p := by
    obtain ⟨q, hq⟩ := e.surjective ⟨x, hx⟩
    exact ⟨q.1, (mem_sdiff.mp q.2).1, (hmem _ _).2 (Or.inr
      ⟨q.2, (congrArg Subtype.val hq).symm⟩)⟩
  obtain ⟨a, hai, hae, him⟩ := hm
  have hp (i : ↥Z) : a i ∈ P := by
    rw [← him]
    exact mem_image_of_mem _ (mem_attach _ _)
  have hneigh (i : ↥Z) : a i = f i.1 ∨ a i ∈ PaidFour.eligible v C i.1 :=
    mem_insert.mp (hae i)
  refine ⟨fun i => pack (a i), ?_, ?_, ?_⟩
  · intro i
    change Safe v C W i.1 (pack (a i))
    by_cases hu : a i ∈ U
    · have hout : a i ∉ C := by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hu
        exact (PaidFour.mem_eligible.mp hj).1
      have hel : a i ∈ PaidFour.eligible v C i.1 :=
        (hneigh i).resolve_left (fun he => hout (he.symm ▸ hf i.1))
      have hn : a i ∉ P \ U := fun h => (mem_sdiff.mp h).2 hu
      simp only [pack, dite_eq_right hn]
      apply safe_singleton hv
      apply hcover i.1 i.2
      intro x hx
      simpa only [value, sum_singleton] using (PaidFour.mem_eligible.mp hel).2 x hx
    · have he : a i = f i.1 :=
        (hneigh i).resolve_right (fun hh => hu (mem_biUnion.mpr ⟨i.1, i.2, hh⟩))
      have hm : a i ∈ P \ U := mem_sdiff.mpr ⟨hp i, hu⟩
      let y := (e ⟨a i, hm⟩).1
      have hy : y ∈ L ∧ y ∉ P := mem_sdiff.mp (e ⟨a i, hm⟩).2
      have hne : a i ≠ y := fun h => hy.2 (h ▸ hp i)
      have hpack : pack (a i) = {a i, y} := dite_eq_left hm
      rw [hpack]
      apply safe_pair _ (card_pair hne)
      · intro j D hd x hx
        apply hsafe j D hd
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_sdiff.mpr ⟨hP (hp i), hu⟩
        · exact mem_sdiff.mpr ⟨hy.1, fun hh => hy.2 (hpure hh)⟩
      · apply hcover i.1 i.2
        intro x hx
        have hbase : v i.1 x ≤ value v i.1 {a i} := by
          simpa only [value, sum_singleton, he] using ht i.1 x hx
        exact hbase.trans (value_mono_of_nonnegative v hv i.1
          (singleton_subset_iff.mpr (mem_insert_self _ _)))
  · intro x
    constructor
    · intro hx
      obtain ⟨p, hpp, hxpack⟩ : ∃ p ∈ P, x ∈ pack p := by
        by_cases hxp : x ∈ P
        · exact ⟨x, hxp, (hmem x x).2 (Or.inl rfl)⟩
        · exact hright x (mem_sdiff.mpr ⟨hx, hxp⟩)
      rw [← him] at hpp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hpp
      exact ⟨i, hxpack⟩
    · rintro ⟨i, hx⟩
      rcases (hmem x (a i)).1 hx with rfl | ⟨hi, rfl⟩
      · exact hP (hp i)
      · exact (mem_sdiff.mp (e ⟨a i, hi⟩).2).1
  · intro i j x hi hj
    apply hai
    rcases (hmem x (a i)).1 hi with hi | ⟨hi, hxi⟩ <;>
      rcases (hmem x (a j)).1 hj with hj | ⟨hj, hxj⟩
    · exact hi.symm.trans hj
    · exact (hmate _ hj (hxj ▸ hi.symm ▸ hp i)).elim
    · exact (hmate _ hi (hxi ▸ hj.symm ▸ hp j)).elim
    · have he : e ⟨a i, hi⟩ = e ⟨a j, hj⟩ := Subtype.ext (hxi.symm.trans hxj)
      exact congrArg Subtype.val (e.injective he)

#print axioms pair_fill
end EFXNPlusFive.VacantMenu
