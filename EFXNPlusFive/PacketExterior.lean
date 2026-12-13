import EFXNPlusFive.PacketMatching
import EFXNPlusFive.PaidInventory
import EFXNPlusFive.TwoTops

/-!
# Releasing an exterior packet without an invoice gap

A minimal block D can be strictly smaller than the unreached set Z.
Outside Z we rematch at the full threshold. On Z minus D the original
receipts, including every pure label, remain in place.
-/

namespace EFXNPlusFive.VacantMenu

open Finset Matching TwoTops

variable {I G : Type*} [Fintype I] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C R : Finset G} {s e : I} {B : I → Finset G}
  {Z D : Finset I} {f : I → G}

theorem ClosedSide.release_rows (h : ClosedSide v C s B Z) (a : VacantMenu v C s B)
    (hDZ : D ⊆ Z) (hsD : s ∈ D) (he : e ∉ Z.erase s) :
    Seats (slots v C s B) (univ \ D) (univ \ insert e (D.erase s)) := by
  obtain ⟨σ,hσ,hslot,himg⟩ := h.release e he
  let X := (univ : Finset I) \ Z
  let O := (univ : Finset I) \ D
  let q : ↥O → I := fun i => if hi : i.1 ∈ X then σ ⟨i.1,hi⟩ else i.1
  have hown (i : ↥O) (hi : i.1 ∉ X) : i.1 ∈ Z.erase s ∧ q i = i.1 := by
    refine ⟨mem_erase.mpr ⟨fun eq => (mem_sdiff.mp i.2).2 (eq.symm ▸ hsD),?_⟩,
      dite_eq_right hi⟩
    by_contra hout
    exact hi (mem_sdiff.mpr ⟨mem_univ _,hout⟩)
  have him (i : ↥X) : σ i ≠ e ∧ σ i ∉ Z.erase s := by
    have hp : σ i ∈ ((univ : Finset I) \ Z.erase s).erase e :=
      himg ▸ mem_image_of_mem σ (mem_attach X i)
    exact ⟨(mem_erase.mp hp).1,(mem_sdiff.mp (mem_erase.mp hp).2).2⟩
  refine ⟨q,?_,?_,?_⟩
  · intro i j hij
    by_cases hi : i.1 ∈ X
    · rw [show q i = σ ⟨i.1,hi⟩ from dite_eq_left hi] at hij
      by_cases hj : j.1 ∈ X
      · rw [show q j = σ ⟨j.1,hj⟩ from dite_eq_left hj] at hij
        exact Subtype.ext (congrArg (fun t : ↥X => t.1) (hσ hij))
      obtain ⟨hjz,hje⟩ := hown j hj
      exact ((him ⟨i.1,hi⟩).2 ((hij.trans hje).symm ▸ hjz)).elim
    obtain ⟨hiz,hie⟩ := hown i hi
    by_cases hj : j.1 ∈ X
    · rw [show q j = σ ⟨j.1,hj⟩ from dite_eq_left hj] at hij
      exact ((him ⟨j.1,hj⟩).2 ((hie.symm.trans hij) ▸ hiz)).elim
    exact Subtype.ext (hie.symm.trans (hij.trans (hown _ hj).2))
  · intro i
    by_cases hi : i.1 ∈ X
    · rw [show q i = σ ⟨i.1,hi⟩ from dite_eq_left hi]
      exact hslot _
    obtain ⟨hz,hq⟩ := hown i hi
    rw [hq]
    have hn := (mem_erase.mp hz).1
    exact (mem_slots _ _).mpr ⟨a.paid _ hn,a.heads _ hn⟩
  · ext j
    constructor
    · intro hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      by_cases hi : i.1 ∈ X
      · rw [show q i = σ ⟨i.1,hi⟩ from dite_eq_left hi]
        obtain ⟨hne,hnot⟩ := him ⟨i.1,hi⟩
        intro hmem
        exact hnot (erase_subset_erase s hDZ ((mem_insert.mp hmem).resolve_left hne))
      obtain ⟨hiz,hie⟩ := hown i hi
      rw [hie]
      intro hmem
      rcases mem_insert.mp hmem with hey | hed
      · exact he (hey ▸ hiz)
      exact (mem_sdiff.mp i.2).2 (mem_of_mem_erase hed)
    · intro hj
      have hnin := (mem_sdiff.mp hj).2
      by_cases hjz : j ∈ Z.erase s
      · have hjd : j ∉ D := fun hd => hnin (mem_insert_of_mem
          (mem_erase.mpr ⟨(mem_erase.mp hjz).1,hd⟩))
        let i : ↥O := ⟨j,mem_sdiff.mpr ⟨mem_univ _,hjd⟩⟩
        have hn : i.1 ∉ X := fun hi => (mem_sdiff.mp hi).2 (mem_of_mem_erase hjz)
        exact mem_image.mpr ⟨i,mem_attach _ _,(hown i hn).2⟩
      have hi : j ∈ ((univ : Finset I) \ Z.erase s).erase e := mem_erase.mpr
        ⟨fun eq => hnin (mem_insert.mpr (Or.inl eq)),mem_sdiff.mpr ⟨mem_univ _,hjz⟩⟩
      rw [← himg] at hi
      obtain ⟨i,_,hi⟩ := mem_image.mp hi
      let t : ↥O := ⟨i.1,mem_sdiff.mpr ⟨mem_univ _,fun hd => (mem_sdiff.mp i.2).2 (hDZ hd)⟩⟩
      exact mem_image.mpr ⟨t,mem_attach _ _,(show q t = σ i from dite_eq_left i.2).trans hi⟩

/-- Exterior assignment with its exact physical inventory and actual head
prices. The inside marks need not be globally unique maximisers. -/
theorem ClosedSide.exterior [Fintype G] (h : ClosedSide v C s B Z)
    (a : VacantMenu v C s B) (hv : ∀ i g, 0 ≤ v i g)
    (_hf : ∀ i, f i ∈ C) (ht : ∀ i, ∀ x ∈ C, v i x ≤ v i (f i))
    (hDZ : D ⊆ Z) (hsD : s ∈ D) (he : e ∉ Z.erase s)
    (hR : (D.erase s).biUnion B ∪ B e = D.biUnion (withTop (PaidFour.eligible v C) f) ∪ R) :
    ∃ Q : I → Finset G,
      (∀ z, (∃ i ∉ D, z ∈ Q i) ↔ z ∉ D.biUnion (withTop (PaidFour.eligible v C) f) ∧ z ∉ R) ∧
      (∀ i ∉ D, ∀ j ∉ D, ∀ z, z ∈ Q i → z ∈ Q j → i = j) ∧
      (∀ i ∉ D, ∀ x ∈ C, v i x ≤ value v i (Q i)) ∧
      (∀ i j, j ∉ D → ∀ z ∈ Q j, value v i ((Q j).erase z) ≤
        if i ∈ D then v i (f i) else value v i (Q i)) := by
  obtain ⟨A,ha,hac,hau⟩ := a.filled_of_seats hv (h.release_rows a hDZ hsD he)
  let o := fun i (hi : i ∉ D) =>
    (⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩ : ↥(univ \ D))
  let Q : I → Finset G := fun i => if hi : i ∉ D then A (o i hi) else ∅
  have hq (i : I) (hi : i ∉ D) : Q i = A (o i hi) := dite_eq_left hi
  have hsafe (i : I) (hi : i ∉ D) : Safe v C (B s) i (Q i) := by
    rw [hq _ hi]
    exact ha _
  have heq : (insert e (D.erase s)).biUnion B =
      D.biUnion (withTop (PaidFour.eligible v C) f) ∪ R := by
    rw [← hR]
    ext x
    simp [or_comm]
  refine ⟨Q,?_,?_,fun i hi => (hsafe i hi).1.1,?_⟩
  · intro z
    rw [← not_or,← mem_union,← heq]
    constructor
    · rintro ⟨i,hi,hzi⟩ hzin
      rw [hq _ hi] at hzi
      obtain ⟨x,hx,hzx⟩ := mem_biUnion.mp ((hac z).mpr ⟨o i hi,hzi⟩)
      obtain ⟨y,hy,hzy⟩ := mem_biUnion.mp hzin
      exact (mem_sdiff.mp hx).2 ((a.unique _ _ _ hzx hzy).symm ▸ hy)
    · intro hnot
      obtain ⟨j,hj⟩ := a.cover z
      have hj' : j ∉ insert e (D.erase s) := fun hm => hnot (mem_biUnion.mpr ⟨j,hm,hj⟩)
      obtain ⟨i,hi⟩ := (hac z).mp
        (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj'⟩,hj⟩)
      have hn := (mem_sdiff.mp i.2).2
      refine ⟨i.1,hn,?_⟩
      rw [hq _ hn]
      exact hi
  · intro i hi j hj z hzi hzj
    rw [hq _ hi] at hzi
    rw [hq _ hj] at hzj
    exact congrArg Subtype.val (hau _ _ z hzi hzj)
  · intro i j hj z hz
    by_cases hi : i ∈ D
    · rw [ite_eq_left hi]
      have hbuy : ∀ g ∈ C, v i g ≤ value v i {f i} := by
        intro g hg
        simpa [value] using ht i g hg
      simpa [value] using
        (hsafe j hj).2 i _ (h.covers hv (hDZ hi) hbuy) z hz
    rw [ite_eq_right hi]
    exact (hsafe j hj).2 i _ (hsafe i hi).1 z hz

end EFXNPlusFive.VacantMenu
