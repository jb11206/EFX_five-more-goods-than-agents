import EFXNPlusFive.FlexibleFrontier

/-!
# A pure label omitted by a three-packet trial

Store the missing singleton k at index s, without treating s as an
occupied row. Real receipts on all other rows pay k, the active atoms
and every active head. Full rematching would make k a bare source.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour TwoTops TwoFlexibleReduction

variable {I G : Type*} {v : I → G → ℝ} {C : Finset G} {k : G}
  {P Z Y : Finset I} {A : I → Finset G} {s u : I} {f : I → G}

def AtFloor (v : I → G → ℝ) (C : Finset G) (k : G) (i : I) (D : Finset G) : Prop :=
  (∀ g ∈ C, v i g ≤ value v i D) ∧ v i k ≤ value v i D

variable [DecidableEq G]

def AtBill (v : I → G → ℝ) (C : Finset G) (k : G) (A : I → Finset G)
    (i : I) (D : Finset G) : Prop :=
  AtFloor v C k i D ∧ ∀ j g, g ∈ A j → value v i ((A j).erase g) ≤ value v i D

structure Mobile (v : I → G → ℝ) (C : Finset G) (k : G) (s : I)
    (P : Finset I) (A : I → Finset G) : Prop where
  three : P.card = 3
  hole : s ∉ P
  extra : k ∉ C
  miss : A s = {k}
  active : ∀ i ∈ P, 2 ≤ (A i).card ∧ A i ⊆ C
  bare : ∀ i ∉ P, ∃ x, x ∉ C ∧ A i = {x}
  outside : ∀ x ∉ C, ∃ i, x ∈ A i
  unique : ∀ i j g, g ∈ A i → g ∈ A j → i = j
  paid : ∀ i, i ≠ s → AtBill v C k A i (A i)

theorem Mobile.index (a : Mobile v C k s P A) {i : I} {g : G} (hg : g ∈ A i) :
    g ∈ C ↔ i ∈ P := by
  refine ⟨?_, fun hi => (a.active i hi).2 hg⟩
  intro hc
  by_contra hn
  obtain ⟨q, hq, he⟩ := a.bare i hn
  rw [he, mem_singleton] at hg
  exact hq (hg ▸ hc)

theorem Mobile.no_k (a : Mobile v C k s P A) {i : I} (hi : i ≠ s) : k ∉ A i :=
  fun hx => hi (a.unique i s _ hx (by rw [a.miss]; exact mem_singleton_self _))

theorem Mobile.disjoint (a : Mobile v C k s P A) (X : Finset I) :
    (↑X : Set I).PairwiseDisjoint A :=
  fun _ _ _ _ hij => disjoint_left.mpr fun {_} hi hj => hij (a.unique _ _ _ hi hj)

theorem Mobile.small_head (a : Mobile v C k s P A) (hv : ∀ i g, 0 ≤ v i g)
    (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (i j : I) (hs : j ∈ P → (A j).card = 2) (g : G) (hg : g ∈ A j) :
    value v i ((A j).erase g) ≤ v i (f i) := by
  by_cases hp : j ∈ P
  · have h1 : ((A j).erase g).card = 1 := by rw [card_erase_of_mem hg, hs hp]
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    have hm : x ∈ A j := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _)
    simpa only [hx, value, sum_singleton] using ht i x ((a.active j hp).2 hm)
  obtain ⟨x, _, he⟩ := a.bare j hp
  rw [he, mem_singleton] at hg
  rw [he, hg, erase_singleton]
  simpa [value] using hv i (f i)

variable [DecidableEq I]

def Shut (v : I → G → ℝ) (C : Finset G) (k : G) (s : I) (A : I → Finset G)
    (Z : Finset I) : Prop :=
  s ∈ Z ∧ ∀ i ∈ Z, ∀ j, AtBill v C k A i (A j) → j ∈ Z.erase s

variable [Fintype I] [Fintype G]

theorem Mobile.shut (a : Mobile v C k s P A) (hv : ∀ i g, 0 ≤ v i g)
    (h8 : C.card = 8) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    ∃ Z, Shut v C k s A Z := by
  classical
  let N (i : I) := univ.filter (fun j => AtBill v C k A i (A j))
  have hn (i j : I) : j ∈ N i ↔ AtBill v C k A i (A j) := by simp [N]
  rcases matchOn_or_violation N univ with ⟨p, hp, he⟩ | ⟨Z, _, hZ⟩
  · let b (i : I) := p ⟨i, mem_univ _⟩
    have hinj : Function.Injective b := fun _ _ h => congrArg Subtype.val (hp h)
    let σ : Equiv.Perm I := Equiv.ofBijective b ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hb (i : I) : AtBill v C k A i (A (σ i)) := (hn i _).1 (he ⟨i, mem_univ _⟩)
    have hpre (i : I) : i ∈ P.map σ.symm.toEmbedding ↔ σ i ∈ P := by
      constructor
      · intro hi
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
        simpa using hj
      · exact fun hi => mem_map.mpr ⟨σ i, hi, σ.symm_apply_apply _⟩
    have hpaid : PaidThree v C (P.map σ.symm.toEmbedding) (fun i => A (σ i)) := by
      refine ⟨by rw [card_map, a.three], fun i hi => a.active _ ((hpre i).1 hi),
        fun i hi => a.bare _ (fun hh => hi ((hpre i).2 hh)), ?_, ?_,
        fun i g hg => (hb i).1.1 g hg, ?_⟩
      · intro g hg
        obtain ⟨j, hj⟩ := a.outside g hg
        exact ⟨σ.symm j, by simpa using hj⟩
      · exact fun _ _ _ hi hj => σ.injective (a.unique _ _ _ hi hj)
      · let orig := (inferInstance : DecidableEq G)
        intro inst
        have eq : inst = orig := Subsingleton.elim _ _
        subst inst
        exact fun i j g hg => (hb i).2 (σ j) g hg
    have hs : A (σ (σ.symm s)) = {k} := by rw [σ.apply_symm_apply, a.miss]
    obtain ⟨i, hi⟩ := bare_wanted hpaid hv h8 no no4 (r := σ.symm s) hs
    have hlt : value v i (A (σ i)) < v i k := by
      change value v i (A (σ i)) < value v i (A (σ (σ.symm s))) at hi
      simpa [a.miss, value] using hi
    exact ((hb i).1.2.not_gt hlt).elim
  · have self (i : I) (hi : i ∈ Z) (his : i ≠ s) : i ∈ Z.biUnion N :=
      mem_biUnion.mpr ⟨i, hi, (hn _ _).2 (a.paid i his)⟩
    have hs : s ∈ Z := by
      by_contra hout
      exact hZ.not_ge (card_le_card (show Z ⊆ Z.biUnion N from
        fun i hi => self i hi (fun he => hout (he ▸ hi))))
    have he : Z.erase s = Z.biUnion N := by
      apply eq_of_subset_of_card_le
      · exact fun i hi => self i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      · have := card_erase_add_one hs
        omega
    refine ⟨Z, hs, ?_⟩
    intro i hi j hj
    rw [he]
    exact mem_biUnion.mpr ⟨i, hi, (hn _ _).2 hj⟩


omit [Fintype G] in
/-- On a row where no inner head exceeds the active and missing-atom
floors, all outside packets and k are below the active floor. -/
theorem Mobile.low (a : Mobile v C k s P A) (h : Shut v C k s A Z)
    (hv : ∀ i g, 0 ≤ v i g) (ht : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    {i : I} (hi : i ∈ Z)
    (hhead : ∀ j ∈ Z, ∀ g ∈ A j, value v i ((A j).erase g) ≤ max (v i (f i)) (v i k)) :
    v i k < v i (f i) ∧ (∀ j ∉ Z, value v i (A j) < v i (f i)) ∧
      ∀ j g, g ∈ A j → value v i ((A j).erase g) ≤ v i (f i) := by
  let O := insert s (univ \ Z)
  have hos : s ∈ O := mem_insert_self _ _
  have hmem (j : I) (hj : j ∉ Z) : j ∈ O :=
    mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hj⟩)
  obtain ⟨r, hr, hmax⟩ := exists_max_image O (fun j => value v i (A j)) ⟨s, hos⟩
  have hk : v i k ≤ value v i (A r) := by
    simpa [a.miss, value] using hmax s hos
  have hlt : value v i (A r) < v i (f i) := by
    by_contra hn
    have hf := le_of_not_gt hn
    have hbill : AtBill v C k A i (A r) := by
      refine ⟨⟨fun g hg => (ht i g hg).trans hf, hk⟩, ?_⟩
      intro j g hg
      by_cases hj : j ∈ Z
      · exact (hhead j hj g hg).trans (max_le hf hk)
      · exact (value_mono_of_nonnegative v hv i (erase_subset _ _)).trans (hmax j (hmem j hj))
    obtain ⟨hrs, hrz⟩ := mem_erase.mp (h.2 i hi r hbill)
    exact (mem_sdiff.mp ((mem_insert.mp hr).resolve_left hrs)).2 hrz
  refine ⟨hk.trans_lt hlt, fun j hj => (hmax _ (hmem j hj)).trans_lt hlt, ?_⟩
  intro j g hg
  by_cases hj : j ∈ Z
  · exact (hhead j hj g hg).trans (max_le le_rfl (hk.trans hlt.le))
  · exact (value_mono_of_nonnegative v hv i (erase_subset _ _)).trans
      ((hmax j (hmem j hj)).trans hlt.le)

omit [Fintype I] in
/-- A low side's inner bare holders seat precisely the globally eligible
outside labels. This remains true when two slots are opened. -/
theorem Mobile.pure (a : Mobile v C k s P A) (hf : ∀ i, f i ∈ C)
    (hlow : ∀ i ∈ Y, v i k < v i (f i))
    (hout : ∀ i ∈ Y, ∀ j ∉ Y, j ∉ P → value v i (A j) < v i (f i)) :
    Seats (eligible v C) (Y.erase s \ P) (Y.biUnion (eligible v C)) := by
  let X := Y.erase s \ P
  have hw (j : ↥X) := a.bare j.1 (mem_sdiff.mp j.2).2
  let b (j : ↥X) := (hw j).choose
  have hb (j : ↥X) : b j ∉ C ∧ A j.1 = {b j} := (hw j).choose_spec
  have hm (j : ↥X) : b j ∈ A j.1 := by rw [(hb j).2]; exact mem_singleton_self _
  have jx (j : ↥X) : j.1 ≠ s ∧ j.1 ∈ Y := mem_erase.mp (mem_sdiff.mp j.2).1
  have hel (j : ↥X) : b j ∈ eligible v C j.1 :=
    mem_eligible.mpr ⟨(hb j).1, fun g hg => by
      simpa [(hb j).2, value] using (a.paid j.1 (jx j).1).1.1 g hg⟩
  refine ⟨b, fun i j he => Subtype.ext (a.unique _ _ _ (hm i) (he.symm ▸ hm j)), hel, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨j.1, (jx j).2, hel j⟩
  · intro hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨hxc, hprice⟩ := mem_eligible.mp hxi
    obtain ⟨j, hj⟩ := a.outside x hxc
    have hjp : j ∉ P := fun he => hxc ((a.index hj).2 he)
    obtain ⟨q, _, he⟩ := a.bare j hjp
    have hA : A j = {x} := by
      have heq : x = q := mem_singleton.mp (he ▸ hj)
      rw [heq, he]
    have hle : v i (f i) ≤ value v i (A j) := by
      simpa [hA, value] using hprice (f i) (hf i)
    have hjY : j ∈ Y := by_contra (fun hn => hle.not_gt (hout i hi j hn hjp))
    have hjs : j ≠ s := by
      intro h
      rw [h, a.miss] at hle
      exact (hlow i hi).not_ge (by simpa [value] using hle)
    let q : ↥X := ⟨j, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hjs, hjY⟩, hjp⟩⟩
    have heq : {b q} = ({x} : Finset G) := (hb q).2.symm.trans hA
    exact mem_image.mpr ⟨q, mem_attach _ _, singleton_inj.mp heq⟩

#print axioms Mobile.shut
#print axioms Mobile.low
#print axioms Mobile.pure
end EFXNPlusFive.FreeHole
