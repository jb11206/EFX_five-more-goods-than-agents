import EFXNPlusFive.CrossNetwork

/-!
# Price tests at the two different exterior reserves

The first reserve z is paid on the actual shifted exterior and
the cheaper-at-entry reserve k is paid on every target path. They need
not be identical or agree in any other row's ordering.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t h : I} {R A : I → Finset G} {k z g u : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]

/-- Pointwise strict failure at the indicated physical reserve. -/
def Below (v : I → G → ℝ) (C : Finset G) (z : G) (i : I) (D : Finset G) : Prop :=
  ¬ AtFloor v C z i D

omit [DecidableEq G] [DecidableEq I] [Fintype G] in
theorem AtFloor.up (a : AtFloor v C z i D) (h : value v i D ≤ value v i K) :
    AtFloor v C z i K := ⟨fun _ hg => (a.1 _ hg).trans h, a.2.trans h⟩

omit [DecidableEq G] [DecidableEq I] [Fintype G] in
theorem Below.lt (h : Below v C z i D) (a : AtFloor v C z i K) :
    value v i D < value v i K := lt_of_not_ge fun hle => h (a.up hle)

omit [DecidableEq G] [DecidableEq I] [Fintype G] in
theorem Below.down (h : Below v C z i D) (h1 : value v i K ≤ value v i D) :
    Below v C z i K := fun hall => h (hall.up h1)

omit [DecidableEq I] [Fintype G] in
theorem floor_bill (a : AtFloor v C z i D) (h : ∀ g ∈ J, Below v C z i (J.erase g)) :
    JointBill v C J z i D := ⟨⟨a.1, fun _ hg => ((h _ hg).lt a).le⟩, a.2⟩

/-- Exactly the portions of the physical corridor used by the price cuts. -/
structure Court (v : I → G → ℝ) (C U S T : Finset G) (X : Finset I)
    (D Y : Finset G) (R : I → Finset G) (z k : G) : Prop
    extends Network v C U S T X where
  nn : ∀ i g, 0 ≤ v i g
  generic : ∀ i, Function.Injective (value v i)
  count : C.card = 8
  no : ¬∃ m : OwnerMap I G, IsEFX v m
  no4 : ¬∃ D P' X, PaidFour v D P' X
  packet : D.card = 2 ∧ D ⊆ C
  pool : Y.card = 3 ∧ Y ⊆ C
  retained : U.card = 3 ∧ U ⊆ C
  sep : Disjoint U D
  sepY : Disjoint U Y
  arms : Disjoint D Y
  initial : Freight X S D R
  live : ∀ i ∉ X, JointBill v C Y z i (R i)
  cheap : ∀ i ∉ X, AtFloor v C k i (R i)
  cost : z ∈ S
  reserve : k ∈ S
  launch : ∀ i ∉ X, ∀ M ⊆ C, AtFloor v C k i M →
    ∃ A, Freight X S M A ∧ ∀ j ∉ X, AtFloor v C k j (A j)

theorem Court.pair_X (a : Court v C U S T X D Y R z k)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hK : K.card = 2 ∧ K ⊆ C)
    (hQD : Disjoint Q D) (hKD : Disjoint K D) (hKQ : Disjoint K Q)
    (hi : i ∈ X) (hj : j ∈ X) (different : ¬ Parallel (jGraph v C S T) X i j)
    (hq : AtFloor v C z j Q) : Below v C z i K := by
  intro hk
  obtain ⟨hj', seats⟩ := a.joint hi hj different
  exact a.initial.pairs_test a.nn a.count a.no a.no4 a.split a.cost a.packet hQ hK hQD hKD hKQ
    hi hj' seats (fun _ _ _ hg => (mem_jGraph.mp hg).2.at a.cost) hk hq
    (fun _ h => ⟨(a.live _ h).1.1, (a.live _ h).2⟩)

theorem Court.pair_L (a : Court v C U S T X D Y R z k)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hK : K.card = 2 ∧ K ⊆ C) (hJ : J.card = 2 ∧ J ⊆ C)
    (hQJ : Disjoint Q J) (hKJ : Disjoint K J) (hKQ : Disjoint K Q)
    (hi : i ∈ X) (hj : j ∈ X) (different : ¬ Parallel (jGraph v C S T) X i j)
    (hk : AtFloor v C k i K) (hq : AtFloor v C k j Q)
    (ht : t ∉ X) : Below v C k t J := by
  intro hbuy
  obtain ⟨A, old, pay⟩ := a.launch t ht J hJ.2 hbuy
  obtain ⟨hj', seats⟩ := a.joint hi hj different
  exact old.pairs_test a.nn a.count a.no a.no4 a.split a.reserve hJ hQ hK hQJ hKJ hKQ
    hi hj' seats (fun _ _ _ hg => (mem_jGraph.mp hg).2.at a.reserve) hk hq pay

theorem Court.triple_X (a : Court v C U S T X D Y R z k)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hK : 2 ≤ K.card ∧ K ⊆ C)
    (hQD : Disjoint Q D) (hKD : Disjoint K D) (hKQ : Disjoint K Q)
    (hi : i ∈ X) (hj : j ∈ X) (different : ¬ Parallel (jGraph v C S T) X i j)
    (hq : AtFloor v C z j Q)
    (inner : ∀ t ∈ X, ∀ g ∈ K, Below v C z t (K.erase g))
    (outer : ∀ t ∉ X, ∀ g ∈ K, value v t (K.erase g) ≤ value v t (R t)) :
    Below v C z i K := by
  intro hk
  obtain ⟨hj', seats⟩ := a.joint hi hj different
  exact a.initial.pad_test a.nn a.count a.no a.no4 a.split a.cost
    (admit_pair a.packet.2 a.packet.1) (admit_pair hQ.2 hQ.1) (admit_self hK.2 hK.1)
    hQD hKD hKQ hi hj' seats
    (fun _ ht _ hg => floor_bill ((mem_jGraph.mp hg).2.at a.cost) (inner _ ht))
    (floor_bill hk (inner _ hi)) (floor_bill hq (inner _ hj))
    (fun t ht => ⟨⟨(a.live t ht).1.1, outer t ht⟩, (a.live t ht).2⟩)

theorem Court.triple_L (a : Court v C U S T X D Y R z k)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hK : K.card = 2 ∧ K ⊆ C) (hJ : 2 ≤ J.card ∧ J ⊆ C)
    (hQJ : Disjoint Q J) (hKJ : Disjoint K J) (hKQ : Disjoint K Q)
    (hi : i ∈ X) (hj : j ∈ X) (different : ¬ Parallel (jGraph v C S T) X i j)
    (hk : Clears v C S i K) (hq : Clears v C S j Q)
    (inner : ∀ t ∈ X, ∀ g ∈ J, Below v C z t (J.erase g))
    (outer : ∀ t ∉ X, ∀ g ∈ J, Below v C k t (J.erase g))
    (ht : t ∉ X) : Below v C k t J := by
  intro hbuy
  obtain ⟨A, old, pay⟩ := a.launch t ht J hJ.2 hbuy
  obtain ⟨hj', seats⟩ := a.joint hi hj different
  have innerBill (u : I) (hu : u ∈ X) (P : Finset G) (huP : Clears v C S u P) :
      JointBill v C J k u P :=
    ⟨(floor_bill (huP.at a.cost) (inner u hu)).1, huP.2 _ a.reserve⟩
  exact old.pad_test a.nn a.count a.no a.no4 a.split a.reserve (admit_self hJ.2 hJ.1)
    (admit_pair hQ.2 hQ.1) (admit_pair hK.2 hK.1) hQJ hKJ hKQ hi hj' seats
    (fun u hu _ hg => innerBill u hu _ (mem_jGraph.mp hg).2)
    (innerBill _ hi _ hk) (innerBill _ hj _ hq)
    (fun u hu => floor_bill (pay u hu) (outer u hu))

section Build
variable [Fintype I] {P E Z : Finset I} {N B : I → Finset G} {f : I → G}
  {s r e p q α w : I} {d x y b l m : G}

theorem Shifted.court (a : Shifted v C s P N U r E B Z e p q t d x y b l m α X w R z k)
    (n : Inventory C s P N) (generic : ∀ i, Function.Injective (value v i))
    (clear : Quartet.Clear (edge v s N))
    (hv : ∀ i g, 0 ≤ v i g) (hf : Floor v C s N)
    (mark : ∀ i, f i ∈ C) (top : ∀ i, ∀ g ∈ C, v i g ≤ v i (f i))
    (h8 : C.card = 8) (no : ¬∃ m : OwnerMap I G, IsEFX v m)
    (no4 : ¬∃ D P' X, PaidFour v D P' X) :
    Court v C U (outerS v C U X) (X.biUnion (headS v C U)) X (B e) (B s) R z k := by
  have net := network a.chamber.toTwoCore (fun _ hi => a.possible hv generic mark top hi)
  have size : U.card = 3 := by rw [← a.persistent]; exact a.second.2
  refine ⟨net, hv, generic, h8, no, no4, ⟨a.pair_size, a.inside e a.active_pair⟩,
    ⟨a.first.2, a.inside s a.first.1⟩, ⟨size, a.sub.trans n.quartet.2⟩, ?_, ?_, ?_,
    a.shipped, fun i hi => ⟨a.guarded i hi, (a.dues i hi).1⟩,
    fun i hi => ⟨(a.guarded i hi).1, (a.dues i hi).2⟩, a.label, a.tendered.bare, ?_⟩
  · exact disjoint_left.mpr fun _ hu he =>
      a.er (a.unique _ _ _ he (a.persistent.symm ▸ hu))
  · exact disjoint_left.mpr fun _ hu hs =>
      a.distinct (a.unique _ _ _ hs (a.persistent.symm ▸ hu))
  · exact disjoint_left.mpr fun _ he hs => a.es (a.unique _ _ _ he hs)
  · intro i hi M hM hbuy
    obtain ⟨A, ha, he, hp⟩ := a.at_target n hf a.tendered clear hi hM
    refine ⟨A, ha, ?_⟩
    intro j hj
    by_cases hji : j = i
    · subst j; rwa [he]
    have hjs : j ≠ s := fun h => hj (h.symm ▸ a.chamber.hole)
    exact ⟨fun _ hg => (hf j hjs _ hg).trans (hp j hj hji).1, (hp j hj hji).2⟩

end Build
#print axioms Court.triple_L
#print axioms Court.triple_X
#print axioms Shifted.court
end EFXNPlusFive.FreeHole
