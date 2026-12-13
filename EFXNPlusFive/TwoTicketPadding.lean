import EFXNPlusFive.TwoTicketCut
import Mathlib.Data.Fintype.EquivFin

/-!
# Padding the two actual interior tickets

One template covers the three possibilities: two interior pads with a
triple in the remaining row, or an additional promoted exterior singleton
with a pair or triple in that row. In the last case no label is left out.
-/

namespace EFXNPlusFive.TwoFlexibleReduction
open Finset

variable {I G : Type*} {v : I → G → ℝ} {C D U Q : Finset G}
  {R H : Finset I} {b : I → G} {t k : I} {X : I → Finset G}
  [DecidableEq I] [DecidableEq G]

/-- The rows of H are padded; the special row t receives Q. -/
structure Dressed (v : I → G → ℝ) (D U Q : Finset G) (H : Finset I)
    (t : I) (b : I → G) (X : I → Finset G) : Prop where
  hole : X t = Q
  distinct : t ∉ H
  range : Q ⊆ D
  pair : ∀ i ∈ H, (X i).card = 2 ∧ X i ⊆ D
  bare : ∀ i ∉ insert t H, b i ∉ D ∧ X i = {b i}
  keep : ∀ i, i ≠ t → b i ∈ X i
  outside : ∀ x ∉ D, ∃ i, x ∈ X i
  unique : ∀ i j g, g ∈ X i → g ∈ X j → i = j
  paid : ∀ i g, g ∈ D → v i g ≤ value v i (X i)
  full : H.card = (U \ Q).card → ∀ x, ∃ i, x ∈ X i

theorem Base.dress (a : Base v C U R t b) (hv : ∀ i g, 0 ≤ v i g)
    (hD : C ⊆ D) (hQ : Q ⊆ U) (hh : t ∉ H)
    (hcard : H.card ≤ (U \ Q).card)
    (hact : ∀ i, i ≠ t → (b i ∈ D ↔ i ∈ H))
    (hprice : ∀ i, i ≠ t → ∀ g ∈ D, v i g ≤ v i (b i))
    (hhole : ∀ g ∈ D, v t g ≤ value v t Q) :
    ∃ X, Dressed v D U Q H t b X := by
  classical
  have hle : Fintype.card ↥H ≤ Fintype.card ↥(U \ Q) := by
    simpa only [Fintype.card_coe] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let p (i : I) : G := if hi : i ∈ H then (e ⟨i, hi⟩).1 else b i
  have hp (i : I) (hi : i ∈ H) : p i ∈ U \ Q := by
    simp only [p, dite_eq_left hi]
    exact (e ⟨i, hi⟩).2
  have hpi : Set.InjOn p (↑H : Set I) := by
    intro i hi j hj he
    have h1 : p i = (e ⟨i, hi⟩).1 := dite_eq_left hi
    have h2 : p j = (e ⟨j, hj⟩).1 := dite_eq_left hj
    rw [h1, h2] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  have hbase (i : I) (hi : i ≠ t) : b i ∉ U := (a.image _).2 ⟨i, hi, rfl⟩
  have hne (i : I) (hi : i ∈ H) : i ≠ t := fun he => hh (he ▸ hi)
  let X (i : I) := if i = t then Q else if i ∈ H then {b i, p i} else {b i}
  have hxt : X t = Q := ite_eq_left rfl
  have hxpair (i : I) (hi : i ∈ H) : X i = {b i, p i} := by
    simp only [X, ite_eq_right (hne i hi), ite_eq_left hi]
  have hxmem (i : I) (hi : i ≠ t) (x : G) :
      x ∈ X i ↔ x = b i ∨ i ∈ H ∧ x = p i := by
    by_cases hm : i ∈ H <;> simp [X, hi, hm]
  have hkeep (i : I) (hi : i ≠ t) : b i ∈ X i := (hxmem i hi _).2 (Or.inl rfl)
  have hcover (x : G) (hx : x ∉ U) : ∃ i, x ∈ X i := by
    obtain ⟨i, hi, rfl⟩ := (a.image _).1 hx
    exact ⟨i, hkeep i hi⟩
  have hno (i : I) (hi : i ≠ t) (x : G) (hx : x ∈ X i) : x ∉ Q := by
    rcases (hxmem i hi x).1 hx with rfl | ⟨hm, rfl⟩
    · exact fun hq => hbase i hi (hQ hq)
    · exact (mem_sdiff.mp (hp i hm)).2
  have hub : U ⊆ D := a.low.trans hD
  refine ⟨X, hxt, hh, hQ.trans hub, ?_, ?_, hkeep,
    fun x hx => hcover x (fun hu => hx (hub hu)), ?_, ?_, ?_⟩
  · intro i hi
    rw [hxpair i hi]
    have hu := (mem_sdiff.mp (hp i hi)).1
    have hn : b i ≠ p i := fun he => hbase i (hne i hi) (he.symm ▸ hu)
    exact ⟨card_pair hn, insert_subset ((hact i (hne i hi)).2 hi)
      (singleton_subset_iff.mpr (hub hu))⟩
  · intro i hi
    have hit : i ≠ t := fun he => hi (he.symm ▸ mem_insert_self _ _)
    have hin : i ∉ H := fun he => hi (mem_insert_of_mem he)
    exact ⟨fun he => hin ((hact i hit).1 he), by simp [X, hit, hin]⟩
  · intro i j g hi hj
    by_cases hit : i = t
    · subst i
      rw [hxt] at hi
      exact by_contra fun hn => hno j (Ne.symm hn) g hj hi
    by_cases hjt : j = t
    · subst j
      rw [hxt] at hj
      exact (hno i hit g hi hj).elim
    rcases (hxmem i hit _).1 hi with hi | ⟨hmi, hi⟩ <;>
      rcases (hxmem j hjt _).1 hj with hj | ⟨hmj, hj⟩
    · exact a.inj _ _ hit hjt (hi.symm.trans hj)
    · exact (hbase i hit (hi ▸ hj.symm ▸ (mem_sdiff.mp (hp _ hmj)).1)).elim
    · exact (hbase j hjt (hj ▸ hi.symm ▸ (mem_sdiff.mp (hp _ hmi)).1)).elim
    · exact hpi hmi hmj (hi.symm.trans hj)
  · intro i g hg
    by_cases hi : i = t
    · subst i
      rw [hxt]
      exact hhole g hg
    exact (hprice i hi g hg).trans (single_le_sum (fun q _ => hv i q) (hkeep i hi))
  · intro he x
    by_cases hxu : x ∈ U
    · by_cases hxq : x ∈ Q
      · exact ⟨t, by rwa [hxt]⟩
      have hfull : H.image p = U \ Q := by
        apply eq_of_subset_of_card_le (image_subset_iff.mpr hp)
        rw [card_image_of_injOn hpi, he]
      have hm : x ∈ H.image p := by rw [hfull]; exact mem_sdiff.mpr ⟨hxu, hxq⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      exact ⟨i, (hxmem i (hne _ hi) _).2 (Or.inr ⟨hi,rfl⟩)⟩
    · exact hcover x hxu


theorem Dressed.efx (a : Dressed v D U Q H t b X) (hv : ∀ i g, 0 ≤ v i g)
    (hguard : ∀ i, i ≠ t → ∀ g ∈ Q, value v i (Q.erase g) ≤ v i (b i)) :
    LiteralEFX v X := by
  intro i j g hg
  by_cases hj : j = t
  · subst j
    rw [a.hole] at hg ⊢
    by_cases hi : i = t
    · subst i
      rw [a.hole]
      exact value_mono_of_nonnegative _ hv _ (erase_subset _ _)
    exact (hguard i hi g hg).trans (single_le_sum (fun q _ => hv i q) (a.keep i hi))
  by_cases hm : j ∈ H
  · have hc : ((X j).erase g).card = 1 := by
      rw [card_erase_of_mem hg, (a.pair j hm).1]
    obtain ⟨x, hx⟩ := card_eq_one.mp hc
    have hxd : x ∈ D :=
      (a.pair j hm).2 (mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _))
    simpa only [hx, value, sum_singleton] using a.paid i x hxd
  have hb := (a.bare j (fun hn => (mem_insert.mp hn).elim hj hm)).2
  rw [hb, mem_singleton] at hg
  rw [hb, hg, erase_singleton]
  simpa [value] using value_nonnegative v hv i (X i)

theorem Dressed.four (a : Dressed v D U Q H t b X)
    (h3 : H.card = 3) (h2 : Q.card = 2) :
    PaidFour v D (insert t H) X := by
  refine ⟨by rw [card_insert_of_notMem a.distinct, h3], ?_,
    fun i hi => ⟨b i, a.bare i hi⟩, a.outside, a.unique, a.paid⟩
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · rw [a.hole]
    exact ⟨h2, a.range⟩
  · exact a.pair i hi

theorem Dressed.three (a : Dressed v D U Q H t b X)
    (h2 : H.card = 2) (h3 : Q.card = 3)
    (hv : ∀ i g, 0 ≤ v i g)
    (hguard : ∀ i, i ≠ t → ∀ g ∈ Q, value v i (Q.erase g) ≤ v i (b i)) :
    PaidThree v D (insert t H) X := by
  refine ⟨by rw [card_insert_of_notMem a.distinct, h2], ?_,
    fun i hi => ⟨b i, a.bare i hi⟩, a.outside, a.unique, a.paid, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rw [a.hole]
      exact ⟨by omega, a.range⟩
    · exact ⟨(a.pair i hi).1.ge, (a.pair i hi).2⟩
  · have hefx := a.efx hv hguard
    let orig := (inferInstance : DecidableEq G)
    intro inst
    have he : inst = orig := Subsingleton.elim _ _
    subst inst
    exact hefx

theorem Base.promote (a : Base v C U R t b) (hv : ∀ i g, 0 ≤ v i g)
    (h6 : U.card = 6) (hk : k ≠ t) (hkr : k ∉ R)
    (hQ : Q ⊆ U) (hsize : Q.card ≤ 3)
    (hpaid : ∀ g ∈ C, v t g ≤ value v t Q)
    (hfirst : ∀ i, i ≠ t → v i (b k) ≤ v i (b i))
    (hlast : v t (b k) ≤ value v t Q) :
    ∃ X, Dressed v (insert (b k) C) U Q (insert k R) t b X := by
  have hh : t ∉ insert k R := fun ht => (mem_insert.mp ht).elim (Ne.symm hk) a.hole
  refine a.dress hv (subset_insert _ _) hQ hh ?_ ?_ ?_ ?_
  · rw [card_insert_of_notMem hkr, a.two, card_sdiff_of_subset hQ, h6]
    omega
  · intro i hi
    rw [mem_insert, mem_insert, a.active i hi]
    exact or_congr ⟨fun he => a.inj i k hi hk he, fun he => congrArg b he⟩ Iff.rfl
  · intro i hi g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact hfirst i hi
    · exact a.paid i hi g hg
  · intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact hlast
    · exact hpaid g hg

theorem Base.promote_pair (a : Base v C U R t b) (hv : ∀ i g, 0 ≤ v i g)
    (h6 : U.card = 6) (hk : k ≠ t) (hkr : k ∉ R)
    (hQ : Q ⊆ U) (hsize : Q.card = 2)
    (hpaid : ∀ g ∈ C, v t g ≤ value v t Q)
    (hfirst : ∀ i, i ≠ t → v i (b k) ≤ v i (b i))
    (hlast : v t (b k) ≤ value v t Q) :
    ∃ D P X, PaidFour v D P X := by
  obtain ⟨X, hx⟩ := a.promote hv h6 hk hkr hQ (by omega) hpaid hfirst hlast
  exact ⟨_, _, X, hx.four (by rw [card_insert_of_notMem hkr, a.two]) hsize⟩

theorem Base.promote_triple [Fintype G] (a : Base v C U R t b)
    (hv : ∀ i g, 0 ≤ v i g) (h6 : U.card = 6) (hk : k ≠ t) (hkr : k ∉ R)
    (hQ : Q ⊆ U) (hsize : Q.card = 3)
    (hpaid : ∀ g ∈ C, v t g ≤ value v t Q)
    (hfirst : ∀ i, i ≠ t → v i (b k) ≤ v i (b i))
    (hlast : v t (b k) ≤ value v t Q)
    (hguard : ∀ i, i ≠ t → ∀ g ∈ Q, value v i (Q.erase g) ≤ v i (b i)) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  obtain ⟨X, hx⟩ := a.promote hv h6 hk hkr hQ hsize.le hpaid hfirst hlast
  have he : (insert k R).card = (U \ Q).card := by
    rw [card_insert_of_notMem hkr, a.two, card_sdiff_of_subset hQ, h6, hsize]
  exact exists_efx_of_bundles v X (hx.full he) hx.unique (hx.efx hv hguard)

#print axioms Base.dress
#print axioms Dressed.three
#print axioms Base.promote_pair
#print axioms Base.promote_triple
end EFXNPlusFive.TwoFlexibleReduction
