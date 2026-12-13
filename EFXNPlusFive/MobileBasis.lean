import EFXNPlusFive.MobileCore
import Mathlib.Data.Fintype.EquivFin

/-!
# Low-side remount for the omitted singleton

On a proper low side keep every internal pure label and extend its
matching by physical top atoms. The exterior is untouched. The newly
matched tops have enough distinct active pads even with one retained
triple on the exterior.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops

variable {I G : Type*} {v : I → G → ℝ} {C D : Finset G} {k : G}
  {P Z R H : Finset I} {A B : I → Finset G} {s u : I} {f b : I → G}
  [DecidableEq G]

/-- Four slots paying every active atom. If one contains more than two
goods then nine active atoms force coverage of the entire inventory. -/
theorem four_exit [Fintype G] (h9 : D.card = 9) (h4 : P.card = 4)
    (ha : ∀ i ∈ P, 2 ≤ (B i).card ∧ B i ⊆ D)
    (hb : ∀ i ∉ P, ∃ g, g ∉ D ∧ B i = {g})
    (ho : ∀ g ∉ D, ∃ i, g ∈ B i)
    (hu : ∀ i j g, g ∈ B i → g ∈ B j → i = j)
    (hp : ∀ i g, g ∈ D → v i g ≤ value v i (B i))
    (he : LiteralEFX v B) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) : False := by
  by_cases hall : ∀ i ∈ P, (B i).card = 2
  · exact no4 ⟨D, P, B, h4, fun i hi => ⟨hall _ hi, (ha i hi).2⟩, hb, ho, hu, hp⟩
  have hmore : ∃ i ∈ P, 2 < (B i).card := by
    by_contra hn
    exact hall (fun i hi => le_antisymm (le_of_not_gt (fun h => hn ⟨i, hi, h⟩)) (ha i hi).1)
  have hdis : (↑P : Set I).PairwiseDisjoint B :=
    fun _ _ _ _ hij => disjoint_left.mpr (fun {_} hi hj => hij (hu _ _ _ hi hj))
  have heq : P.biUnion B = D := by
    apply eq_of_subset_of_card_le (biUnion_subset_iff_forall_subset.mpr (fun i hi => (ha i hi).2))
    rw [card_biUnion hdis, h9]
    have hsum : (∑ _i ∈ P, 2 : ℕ) < ∑ i ∈ P, (B i).card :=
      sum_lt_sum (fun i hi => (ha i hi).1) hmore
    have h8 : 8 < ∑ i ∈ P, (B i).card := by simpa [h4] using hsum
    omega
  apply no
  apply exists_efx_of_bundles v B _ hu he
  intro g
  by_cases hg : g ∈ D
  · rw [← heq] at hg
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hg
    exact ⟨i, hi⟩
  · exact ho g hg

variable [DecidableEq I]

structure Low (v : I → G → ℝ) (k : G) (f : I → G) (A : I → Finset G)
    (Z : Finset I) : Prop where
  cheap : ∀ i ∈ Z, v i k < v i (f i)
  reject : ∀ i ∈ Z, ∀ j ∉ Z, value v i (A j) < v i (f i)
  heads : ∀ i ∈ Z, ∀ j g, g ∈ A j → value v i ((A j).erase g) ≤ v i (f i)

/-- The new tickets are genuine eligible singleton receipts at their
buyers. Their exterior separation follows from the low-side guard. -/
structure Basis (v : I → G → ℝ) (C : Finset G) (k : G) (f : I → G)
    (A : I → Finset G) (Z H : Finset I) (b : I → G) : Prop where
  sub : H ⊆ Z
  injective : Set.InjOn b (↑Z : Set I)
  active : ∀ i ∈ Z, b i ∈ insert k C ↔ i ∈ H
  priced : ∀ i ∈ Z, v i (f i) ≤ v i (b i)
  separate : ∀ i ∈ Z, ∀ j ∉ Z, b i ∉ A j
  retain : ∀ x ∉ insert k C, ∀ i ∈ Z, x ∈ A i → ∃ j ∈ Z, b j = x

variable [Fintype G] [Fintype I]

theorem Mobile.basis (a : Mobile v C k s P A)
    (rank : Rank v C f) (hv : ∀ i g, 0 ≤ v i g)
    (hw : ∃ i, ∀ g ∈ C, v i g ≤ v i k) (hs : s ∈ Z)
    (low : Low v k f A Z) :
    ∃ H b, Basis v C k f A Z H b ∧ H.card + (P \ Z).card = 4 := by
  classical
  have hpr : Z ≠ univ := by
    intro he
    obtain ⟨i, hi⟩ := hw
    exact (low.cheap i (by rw [he]; exact mem_univ _)).not_ge (hi _ (rank.mark i))
  let N := eligible v C
  let T := Z.biUnion N
  have hp := a.pure rank.mark low.cheap (fun i hi j hj _ => low.reject i hi j hj)
  have hs0 : Seats (withTop N f) (Z.erase s \ P) T := by
    obtain ⟨p, hi, he, him⟩ := hp
    exact ⟨p, hi, fun i => mem_insert_of_mem (he _), him⟩
  obtain ⟨Q, hTQ, q, hq, hqe, him⟩ := (rank.augment Z hpr).extend_seats hs0
    (sdiff_subset.trans (erase_subset s Z))
  let b (i : I) := if hi : i ∈ Z then q ⟨i,hi⟩ else f i
  have hb (i : I) (hi : i ∈ Z) : b i = q ⟨i, hi⟩ := dite_eq_left hi
  have hinj : Set.InjOn b (↑Z : Set I) := by
    intro i hi j hj he
    rw [hb i hi, hb j hj] at he
    exact congrArg Subtype.val (hq he)
  have hel (i : I) (hi : i ∈ Z) : b i = f i ∨ b i ∈ N i := by
    rw [hb i hi]
    exact mem_insert.mp (hqe ⟨i,hi⟩)
  have hprice (i : I) (hi : i ∈ Z) : v i (f i) ≤ v i (b i) := by
    rcases hel i hi with he | he
    · rw [he]
    · exact (mem_eligible.mp he).2 _ (rank.mark i)
  have hbk (i : I) (hi : i ∈ Z) : b i ≠ k :=
    fun he => (low.cheap i hi).not_ge (he ▸ hprice i hi)
  let H := Z.filter (fun i => b i ∈ C)
  have hH (i : I) : i ∈ H ↔ i ∈ Z ∧ b i ∈ C := mem_filter
  have hsub : H ⊆ Z := filter_subset _ _
  have hT (x : G) (hx : x ∈ T) : ∃ i ∈ Z, b i = x := by
    have hm := hTQ hx
    rw [← him] at hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact ⟨i.1, i.2, hb i.1 i.2⟩
  refine ⟨H, b, ⟨hsub, hinj, ?_, hprice, ?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [mem_insert, hH, hbk i hi, hi, false_or, true_and]
  · intro i hi j hj hm
    exact (low.reject i hi j hj).not_ge ((hprice i hi).trans
      (single_le_sum (fun g _ => hv i g) hm))
  · intro x hx i hi hxi
    apply hT
    have hnp : i ∉ P := fun h => hx (mem_insert_of_mem ((a.active i h).2 hxi))
    have his : i ≠ s := by
      intro he
      rw [he, a.miss, mem_singleton] at hxi
      exact hx (hxi.symm ▸ mem_insert_self _ _)
    obtain ⟨g, hg, hg'⟩ := a.bare i hnp
    rw [hg', mem_singleton] at hxi
    subst x
    exact mem_biUnion.mpr ⟨i, hi, mem_eligible.mpr ⟨hg, fun y hy => by
      simpa [hg', value] using (a.paid i his).1.1 y hy⟩⟩
  · have hsingle : (Z \ H).image b = T := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        obtain ⟨hiz, hih⟩ := mem_sdiff.mp hi
        exact mem_biUnion.mpr ⟨i, hiz, (hel i hiz).resolve_left (fun he =>
          hih ((hH i).2 ⟨hiz, he.symm ▸ rank.mark i⟩))⟩
      · intro hx
        obtain ⟨i, hi, he⟩ := hT x hx
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
        refine mem_image.mpr ⟨i, mem_sdiff.mpr ⟨hi, ?_⟩, he⟩
        exact fun hh => (mem_eligible.mp hj).1 (he ▸ ((hH i).1 hh).2)
    have hzs : (Z \ H).card = (Z.erase s \ P).card := by
      rw [← card_image_of_injOn (hinj.mono (show (↑(Z \ H) : Set I) ⊆ ↑Z from
        fun _ hi => (mem_sdiff.mp hi).1)), hsingle]
      exact hp.card_eq.symm
    have hswap : (Z.erase s) ∩ P = P ∩ Z := by
      ext i
      rw [mem_inter, mem_erase, mem_inter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
        ⟨⟨fun e => a.hole (e ▸ h.1), h.2⟩, h.1⟩⟩
    have h1 := card_sdiff_add_card_eq_card hsub
    have h2 := card_sdiff_add_card_inter (Z.erase s) P
    rw [hswap] at h2
    have h3 := card_sdiff_add_card_inter P Z
    have h4 := card_erase_add_one hs
    have h5 := a.three
    omega

#print axioms four_exit
#print axioms Mobile.basis
end EFXNPlusFive.FreeHole
