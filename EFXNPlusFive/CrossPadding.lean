import EFXNPlusFive.CrossFirst

/-!
# A single physical test for paid pair and triple reservations

Seat any two disjoint inner offers at two genuine holes, and use a
third exterior offer with all remaining pure labels. Every receipt must
buy the common pure reserve k and each literal head of the distinguished
packet J. If all three packets are pairs, one free atom can pad k with
another left spare. If a packet is a triple the same padding completes.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U : Finset G} {X : Finset I}
  {s r i j e : I} {R H : I → Finset G} {k z : G}
  [de : DecidableEq G] [DecidableEq I] [Fintype G]

def JointBill (v : I → G → ℝ) (C J : Finset G) (k : G) (i : I) (D : Finset G) : Prop :=
  Covers v C J i D ∧ v i k ≤ value v i D

def Admissible (C J D : Finset G) : Prop :=
  D ⊆ C ∧ 2 ≤ D.card ∧ (D.card = 2 ∨ D = J)

omit [DecidableEq I] [Fintype G] [DecidableEq G] in
theorem admit_pair (h : D ⊆ C) (h2 : D.card = 2) : Admissible C J D :=
  ⟨h, h2.ge, Or.inl h2⟩

omit [DecidableEq I] [Fintype G] [DecidableEq G] in
theorem admit_self (h : D ⊆ C) (h2 : 2 ≤ D.card) : Admissible C D D :=
  ⟨h, h2, Or.inr rfl⟩

omit [DecidableEq I] [Fintype G] in
theorem Admissible.safe (a : Admissible C J D) (h : Covers v C J i D) :
    VacantMenu.Safe v C J i D := by
  rcases a.2.2 with hc | rfl
  · exact safe_pair h hc (fun _ _ hd _ hx => hd.1 _ (a.1 hx))
  exact ⟨h, fun _ _ hd => hd.2⟩

omit [DecidableEq I] [Fintype G] in
theorem JointBill.up (a : JointBill v C J k i D)
    (h : value v i D ≤ value v i Q) : JointBill v C J k i Q :=
  ⟨⟨fun _ hg => (a.1.1 _ hg).trans h, fun _ hg => (a.1.2 _ hg).trans h⟩, a.2.trans h⟩

omit [DecidableEq I] [Fintype G] in
theorem JointBill.pair (h : AtFloor v C k i D) (hJ : J ⊆ C) (hc : J.card = 2) :
    JointBill v C J k i D := by
  refine ⟨⟨h.1, ?_⟩, h.2⟩
  intro g hg
  have h1 : (J.erase g).card = 1 := by rw [card_erase_of_mem hg, hc]
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  have hm : x ∈ J := mem_of_mem_erase (by rw [hx]; exact mem_singleton_self _)
  simpa [value, hx] using h.1 x (hJ hm)

theorem Freight.pad_test (a : Freight X S D R)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (u : Partition C S T) (hk : k ∈ S) (hD : Admissible C J D)
    (hQ : Admissible C J Q) (hK : Admissible C J K)
    (hQD : Disjoint Q D) (hKD : Disjoint K D) (hKQ : Disjoint K Q)
    (hi : i ∈ X) (hj : j ∈ X.erase i) (seats : Seats H ((X.erase i).erase j) T)
    (high : ∀ t ∈ X, ∀ g ∈ H t, JointBill v C J k t {g})
    (payK : JointBill v C J k i K) (payQ : JointBill v C J k j Q)
    (out : ∀ t ∉ X, JointBill v C J k t (R t)) : False := by
  obtain ⟨V, x, pay⟩ := rack_of_seats hi hj seats
    (disjoint_left.mpr fun _ ht hq => u.right ht (hQ.1 hq))
    (JointBill v C J k) payQ high
  have hsep : Disjoint K ((T ∪ Q) ∪ (S ∪ D)) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨disjoint_left.mpr (fun _ h ht => u.right ht (hK.1 h)), hKQ⟩,
      disjoint_union_right.mpr ⟨disjoint_left.mpr (fun _ h hs => u.left hs (hK.1 h)), hKD⟩⟩
  obtain ⟨cov, uniq⟩ := x.merge a.cover a.unique (u.separate hQ.1 hD.1 hQD) hsep
  obtain ⟨e, he, heD, bare⟩ := a.owner
  let A := combine X i V R K
  let P : Finset I := {i,j,e}
  have hji := (mem_erase.mp hj).1
  have hjx := (mem_erase.mp hj).2
  have hei : e ≠ i := fun h => he (h.symm ▸ hi)
  have hej : e ≠ j := fun h => he (h.symm ▸ hjx)
  have paid (t : I) : JointBill v C J k t (A t) := by
    by_cases h : t = i
    · subst t; unfold A; rw [combine_on]; exact payK
    by_cases hm : t ∈ X
    · unfold A; rw [combine_in (mem_erase.mpr ⟨h, hm⟩)]; exact pay t (mem_erase.mpr ⟨h, hm⟩)
    unfold A; rw [combine_out hi hm]; exact out t hm
  have good (t : I) (ht : t ∈ P) : Admissible C J (A t) := by
    rcases mem_insert.mp ht with h | h
    · subst t; unfold A; rw [combine_on]; exact hK
    rcases mem_insert.mp h with h | h
    · subst t; unfold A; rw [combine_in hj, x.pair]; exact hQ
    have hte := mem_singleton.mp h
    subst t; unfold A; rw [combine_out hi he, heD]; exact hD
  have pure (t : I) (ht : t ∉ P) : ∃ g ∉ C, A t = {g} := by
    have hti : t ≠ i := fun h => ht (h.symm ▸ mem_insert_self _ _)
    have htj : t ≠ j := fun h => ht (h.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hte : t ≠ e := fun h =>
      ht (h.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    by_cases hm : t ∈ X
    · have ht' := mem_erase.mpr ⟨hti, hm⟩
      obtain ⟨g, hg, heq⟩ := x.bare t ht' htj
      exact ⟨g, u.right hg, (combine_in ht').trans heq⟩
    obtain ⟨g, hg, heq⟩ := bare t hm hte
    exact ⟨g, u.left hg, (combine_out hi hm).trans heq⟩
  have safe (t : I) : VacantMenu.Safe v C J t (A t) := by
    by_cases ht : t ∈ P
    · exact (good t ht).safe (paid t).1
    obtain ⟨g, _, heq⟩ := pure t ht
    have hb := (paid t).1
    rw [heq] at hb ⊢
    exact safe_singleton hv hb
  have three : P.card = 3 := by
    have hin : i ∉ ({j,e} : Finset I) := by simp [hji.symm, hei.symm]
    unfold P; rw [card_insert_of_notMem hin, card_pair hej.symm]
  have hA : PaidThree v C P A := by
    refine ⟨three, fun t ht => ⟨(good _ ht).2.1, (good _ ht).1⟩, pure, ?_, uniq,
      fun t => (paid t).1.1, ?_⟩
    · intro g hg
      apply (cov g).mp
      have hm : g ∈ S ∪ T := by rw [u.union]; exact mem_sdiff.mpr ⟨mem_univ _, hg⟩
      rcases mem_union.mp hm with h | h
      · exact mem_union_left _ (mem_union_right _ (mem_union_left _ h))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    · intro dg
      have hh := Subsingleton.elim dg de
      subst dg
      intro t j g hg
      exact (safe j).2 t _ (paid t).1 _ hg
  obtain ⟨t, htk⟩ := hA.outside k (u.left hk)
  have htp : t ∉ P := fun h => u.left hk ((hA.active t h).2 htk)
  obtain ⟨g, _, heq⟩ := pure _ htp
  rw [heq, mem_singleton] at htk
  obtain ⟨j, hj⟩ := TwoFlexibleReduction.bare_wanted hA hv h8 no no4 heq
  have hle := (paid j).2
  unfold TwoFlexibleReduction.edge at hj
  rw [heq, show ({g} : Finset G) = {k} by rw [htk]] at hj
  exact hj.not_ge (by simpa [value] using hle)

theorem Freight.pairs_test (a : Freight X S D R)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X)
    (u : Partition C S T) (hk : k ∈ S) (hD : D.card = 2 ∧ D ⊆ C)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hK : K.card = 2 ∧ K ⊆ C)
    (hQD : Disjoint Q D) (hKD : Disjoint K D) (hKQ : Disjoint K Q)
    (hi : i ∈ X) (hj : j ∈ X.erase i) (seats : Seats H ((X.erase i).erase j) T)
    (high : ∀ t ∈ X, ∀ g ∈ H t, AtFloor v C k t {g})
    (payK : AtFloor v C k i K) (payQ : AtFloor v C k j Q)
    (out : ∀ t ∉ X, AtFloor v C k t (R t)) : False :=
  a.pad_test hv h8 no no4 u hk (admit_pair hD.2 hD.1)
    (admit_pair hQ.2 hQ.1) (admit_pair hK.2 hK.1) hQD hKD hKQ hi hj seats
    (fun _ ht _ hg => JointBill.pair (high _ ht _ hg) hD.2 hD.1)
    (JointBill.pair payK hD.2 hD.1) (JointBill.pair payQ hD.2 hD.1)
    (fun _ ht => JointBill.pair (out _ ht) hD.2 hD.1)

#print axioms Freight.pad_test
#print axioms Freight.pairs_test
end EFXNPlusFive.FreeHole
