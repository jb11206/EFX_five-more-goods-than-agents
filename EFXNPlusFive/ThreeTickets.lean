import EFXNPlusFive.ThreeDefect
import Mathlib.Data.Fintype.EquivFin

/-! A full pure-plus-top seating gives a real paid 222 seed, not just
a graph certificate. The three top labels are padded with three distinct
unused C labels. The two spare labels remain outside the seed packets. -/
namespace EFXNPlusFive.RankSplit
open Finset EFXNPlusFive.Matching EFXNPlusFive.TwoTops EFXNPlusFive.PaidFour

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

set_option maxHeartbeats 1000000 in
theorem three_entrance_marked
    {v : I → G → ℝ} {C : Finset G} {f : I → G}
    (hv : ∀ i g, 0 ≤ v i g) (hc : C.card = 8)
    (hmax : ∀ i g, g ∈ C → v i g ≤ v i (f i))
    (h : ThreeEntrance (eligible v C) f univ (univ \ C)) :
    ∃ P B, PaidThree v C P B ∧ (∀ i ∈ P, (B i).card = 2) ∧
      Set.InjOn f (↑P : Set I) ∧ ∀ i ∈ P, f i ∈ B i := by
  classical
  obtain ⟨Q,hSQ,⟨s,hs,hseat,himage⟩,hthree,_⟩ := h
  let r (i : I) : G := s ⟨i,mem_univ i⟩
  have hr : Function.Injective r := fun _ _ he => congrArg Subtype.val (hs he)
  have he (i : I) : r i ∈ withTop (eligible v C) f i := hseat _
  have hQ : (univ : Finset I).image r = Q := by
    rw [← himage]
    ext g
    constructor
    · rintro hg
      obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      exact mem_image_of_mem _ (mem_attach _ ⟨i,mem_univ _⟩)
    · rintro hg
      obtain ⟨i,_,rfl⟩ := mem_image.mp hg
      exact mem_image_of_mem _ (mem_univ i.1)
  have hrQ (i : I) : r i ∈ Q := hQ ▸ mem_image_of_mem r (mem_univ i)
  let P : Finset I := univ.filter (fun i => r i ∈ C)
  let H : Finset G := Q \ (univ \ C)
  have hP (i : I) : i ∈ P ↔ r i ∈ C := by simp [P]
  have hHC : H ⊆ C := by
    intro g hg
    by_contra hn
    exact (mem_sdiff.mp hg).2 (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  have hrf (i : I) (hi : i ∈ P) : r i = f i := by
    rcases mem_insert.mp (he i) with heq | hout
    · exact heq
    · exact ((mem_eligible.mp hout).1 ((hP i).1 hi)).elim
  have hPimage : P.image r = H := by
    ext g
    constructor
    · intro hg
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
      exact mem_sdiff.mpr ⟨hrQ i, fun hn => (mem_sdiff.mp hn).2 ((hP i).1 hi)⟩
    · intro hg
      have hmem := (mem_sdiff.mp hg).1
      rw [← hQ] at hmem
      obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
      exact mem_image_of_mem _ ((hP i).2 (hHC hg))
  have hpc : P.card = 3 := by
    rw [← card_image_of_injective _ hr,hPimage]
    exact hthree
  let R := C \ H
  have hR : R.card = 5 := by
    have := card_sdiff_add_card_eq_card hHC
    change R.card + H.card = C.card at this
    change H.card = 3 at hthree
    omega
  have hle : Fintype.card ↥P ≤ Fintype.card ↥R := by
    simp [hpc,hR]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let pad (i : I) : G := if hi : i ∈ P then (e ⟨i,hi⟩).1 else r i
  have hpad (i : I) (hi : i ∈ P) : pad i ∈ R := by
    simp [pad,hi]
  have hpad_inj (i j : I) (hi : i ∈ P) (hj : j ∈ P) (heq : pad i = pad j) : i = j := by
    have hab : (e ⟨i,hi⟩).1 = (e ⟨j,hj⟩).1 := by simpa [pad,hi,hj] using heq
    exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  have hnodup (i j : I) (hi : i ∈ P) : pad i ≠ r j := by
    intro heq
    have hp := mem_sdiff.mp (hpad i hi)
    have hj : r j ∈ C := heq ▸ hp.1
    exact hp.2 (heq.symm ▸ mem_sdiff.mpr ⟨hrQ j,fun hn => (mem_sdiff.mp hn).2 hj⟩)
  let B (i : I) : Finset G := if i ∈ P then {r i,pad i} else {r i}
  have hB (i : I) (hi : i ∈ P) : B i = {r i,pad i} := ite_eq_left hi
  have hBn (i : I) (hi : i ∉ P) : B i = {r i} := ite_eq_right hi
  have hmem (i : I) : r i ∈ B i := by
    by_cases hi : i ∈ P
    · simp [hB i hi]
    · simp [hBn i hi]
  have hsplit (i : I) (g : G) (hg : g ∈ B i) : g = r i ∨ i ∈ P ∧ g = pad i := by
    by_cases hi : i ∈ P
    · rw [hB i hi,mem_insert,mem_singleton] at hg
      exact hg.imp id (fun he => ⟨hi,he⟩)
    · rw [hBn i hi,mem_singleton] at hg
      exact Or.inl hg
  have hcp (i : I) (hi : i ∈ P) : (B i).card = 2 := by
    rw [hB i hi,card_pair (Ne.symm (hnodup i i hi))]
  have hsub (i : I) (hi : i ∈ P) : B i ⊆ C := by
    intro g hg
    rcases hsplit i g hg with rfl | ⟨hp,rfl⟩
    · exact (hP i).1 hi
    · exact (mem_sdiff.mp (hpad i hp)).1
  have hpaid (i : I) (g : G) (hg : g ∈ C) : v i g ≤ value v i (B i) := by
    have hbi (q : G) (hq : q ∈ B i) : v i q ≤ value v i (B i) := by
      simpa [value] using single_le_sum (f := v i) (fun g _ => hv i g) hq
    rcases mem_insert.mp (he i) with htop | hbare
    · exact (htop.symm ▸ hmax i g hg).trans (hbi _ (hmem i))
    · exact ((mem_eligible.mp hbare).2 _ hg).trans (hbi _ (hmem i))
  refine ⟨P,B,⟨hpc,fun i hi => ⟨(hcp i hi).ge,hsub i hi⟩,?_,?_,?_,hpaid,?_⟩,hcp,?_,?_⟩
  · intro i hi
    exact ⟨r i,fun hc => hi ((hP i).2 hc),hBn i hi⟩
  · intro g hg
    have hq : g ∈ Q := hSQ (mem_sdiff.mpr ⟨mem_univ _,hg⟩)
    rw [← hQ] at hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact ⟨i,hmem i⟩
  · intro i j g hi hj
    rcases hsplit i g hi with hi | ⟨hpi,hi⟩
    · rcases hsplit j g hj with hj | ⟨hpj,hj⟩
      · exact hr (hi.symm.trans hj)
      · exact (hnodup j i hpj (hj.symm.trans hi)).elim
    · rcases hsplit j g hj with hj | ⟨hpj,hj⟩
      · exact (hnodup i j hpi (hi.symm.trans hj)).elim
      · exact hpad_inj _ _ hpi hpj (hi.symm.trans hj)
  · intro _ i j g hg
    by_cases hj : j ∈ P
    · have hc1 : ((B j).erase g).card = 1 := by
        have h1 := card_erase_add_one hg
        have h2 := hcp j hj
        omega
      obtain ⟨z,hz⟩ := card_eq_one.mp hc1
      have hzmem : z ∈ B j := mem_of_mem_erase (by rw [hz]; exact mem_singleton_self _)
      simpa [hz,value] using hpaid i z (hsub j hj hzmem)
    · rw [hBn j hj,mem_singleton] at hg
      rw [hBn j hj,hg,erase_singleton]
      exact sum_nonneg (fun g _ => hv i g)
  · intro i hi j hj heq
    exact hr ((hrf i hi).trans (heq.trans (hrf j hj).symm))
  · intro i hi
    rw [← hrf i hi]
    exact hmem i

theorem three_entrance_paid
    {v : I → G → ℝ} {C : Finset G} {f : I → G}
    (hv : ∀ i g, 0 ≤ v i g) (hc : C.card = 8)
    (hmax : ∀ i g, g ∈ C → v i g ≤ v i (f i))
    (h : ThreeEntrance (eligible v C) f univ (univ \ C)) :
    ∃ P B, PaidThree v C P B ∧ (∀ i ∈ P, (B i).card = 2) := by
  obtain ⟨P,B,hp,hpair,_,_⟩ := three_entrance_marked hv hc hmax h
  exact ⟨P,B,hp,hpair⟩

#print axioms three_entrance_marked
#print axioms three_entrance_paid
end EFXNPlusFive.RankSplit
