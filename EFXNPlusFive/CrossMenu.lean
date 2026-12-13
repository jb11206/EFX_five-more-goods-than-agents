import EFXNPlusFive.CrossYHeads
import EFXNPlusFive.FreeVenue

/-!
# A common four-label release test

Offer any selected heads of a four-label set along with the old pair.
The old exterior receipts must pay the deletions of each offered head.
An inner reservation at the common bill supports the vacancy, all pure
omissions, and the actual quartet. No particular seat need remain fixed.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t h p α : I} {R A : I → Finset G} {k z g u x y b l m : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]


theorem Network.berth (a : Network v C U S T X)
    (support : ∃ i ∈ X, Clears v C S i Q) :
    ∃ t, Berth X T t Q (Clears v C S) := by
  obtain ⟨i, hi, bill⟩ := support
  obtain ⟨t, ht, seats⟩ := a.expose_j hi
  have h := mem_erase.mp ht
  have eq : (X.erase t).erase i = (X.erase i).erase t := by
    ext; simp [and_left_comm]
  refine ⟨t, h.2, i, mem_erase.mpr ⟨h.1.symm, hi⟩, jGraph v C S T, ?_, bill,
    fun _ _ _ hg => (mem_jGraph.mp hg).2⟩
  rwa [eq]

omit [DecidableEq I] in
theorem Court.inlay (a : Court v C U S T X D Y R z k) (hg : g ∈ U) :
    ((insert g Y).card = 4 ∧ insert g Y ⊆ C) ∧ Disjoint D (insert g Y) ∧
      Disjoint (U.erase g) (insert g Y) :=
  ⟨⟨by rw [card_insert_of_notMem (disjoint_left.mp a.sepY hg), a.pool.1],
    insert_subset (a.retained.2 hg) a.pool.2⟩,
    disjoint_insert_right.mpr ⟨disjoint_left.mp a.sep hg, a.arms⟩,
    disjoint_insert_right.mpr ⟨notMem_erase _ _, a.sepY.mono_left (erase_subset _ _)⟩⟩

omit [DecidableEq I] in
theorem Court.inlay_head (a : Court v C U S T X D Y R z k) (hg : g ∈ U) (hu : u ∈ insert g Y) :
    ((insert g Y).erase u).card = 3 ∧ (insert g Y).erase u ⊆ C :=
  ⟨by rw [card_erase_of_mem hu, (a.inlay hg).1.1],
    (erase_subset _ _).trans (a.inlay hg).1.2⟩

theorem Court.retained_pair (a : Court v C U S T X D Y R z k)
    (cur : Freight X S J A)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hK : K.card = 2 ∧ K ⊆ C) (hJ : J.card = 3 ∧ J ⊆ C)
    (hQJ : Disjoint Q J) (hKJ : Disjoint K J) (hKQ : Disjoint K Q)
    (hi : i ∈ X) (hj : j ∈ X) (different : ¬ Parallel (jGraph v C S T) X i j)
    (hq : AtFloor v C z j Q)
    (inner : ∀ t ∈ X, ∀ g ∈ J, Below v C z t (J.erase g))
    (outer : ∀ t ∉ X, JointBill v C J z t (A t)) : Below v C z i K := by
  intro hk
  obtain ⟨hj', seats⟩ := a.joint hi hj different
  exact cur.pad_test a.nn a.count a.no a.no4 a.split a.cost
    (admit_self hJ.2 (by rw [hJ.1]; decide)) (admit_pair hQ.2 hQ.1) (admit_pair hK.2 hK.1)
    hQJ hKJ hKQ hi hj' seats
    (fun _ ht _ hg => floor_bill ((mem_jGraph.mp hg).2.at a.cost) (inner _ ht))
    (floor_bill hk (inner _ hi)) (floor_bill hq (inner _ hj)) outer

variable [Fintype I] {P E Z : Finset I} {N B W : I → Finset G} {f : I → G}
  {s r e q w : I} {d : G}

theorem Court.front (a : Court v C U S T X D Y R z k) (venue : Venue v C s P N X)
    (witnessY : ∃ i, FromPair v s P N i ∧ ∀ h ∈ C, v i h ≤ value v i Y)
    (hg : g ∈ U) (support : ∃ i ∈ X, Clears v C S i (U.erase g))
    (exc : V ⊆ insert g Y)
    (low : ∀ i ∈ X, ∀ u ∈ insert g Y, Below v C z i ((insert g Y).erase u))
    (old : ∀ u ∈ V, ∀ i ∉ X, Covers v C ((insert g Y).erase u) i (R i))
    (extra : ∀ u ∈ insert g Y, u ∉ V → ∀ i ∉ X, Below v C k i ((insert g Y).erase u)) :
    ∃ u ∈ V, ∃ A, Keeps v X R A ∧ Freight X S ((insert g Y).erase u) A ∧ Buys v X A D := by
  obtain ⟨t, berth⟩ := a.berth support
  obtain ⟨shape, hD, hQ⟩ := a.inlay hg
  have qd := a.sep.mono_left (erase_subset g U)
  let F := V.image fun u => (insert g Y).erase u
  have offer : ∀ J ∈ F, (J.card = 3 ∧ J ⊆ C) ∧ Disjoint D J ∧
      (∀ i ∉ X, Covers v C J i (R i)) ∧
      ∃ Q t, (Q.card = 2 ∧ Q ⊆ C) ∧ Disjoint Q D ∧ Disjoint Q J ∧
        Berth X T t Q (Total v C S J) := by
    intro J hJ
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hJ
    refine ⟨a.inlay_head hg (exc hu), hD.mono_right (erase_subset _ _), old _ hu,
      U.erase g, t, a.rest_shape hg, qd, hQ.mono_right (erase_subset _ _), berth.map ?_⟩
    intro i hi Q hq
    exact ⟨⟨hq.1, fun _ _ =>
      ((value_mono_of_nonnegative v a.nn _ (erase_subset _ _)).trans
        ((low i hi u (exc hu)).lt (hq.at a.cost)).le)⟩, hq.2⟩
  obtain ⟨A, keep, ⟨cur, buys⟩ | ⟨J, hJ, cur, buys⟩⟩ := venue.menu a.nn a.split a.initial a.packet offer
  · obtain ⟨i, hi, base⟩ := witnessY
    exfalso
    apply venue.release a.split a.count cur (a.rest_shape hg) a.packet shape qd hQ hD
      (berth.map fun j hj _ h => (floor_bill (h.at a.cost) (low j hj)).1) _
      ⟨i, hi, fun _ hc => (base _ hc).trans (value_mono_of_nonnegative v a.nn i (subset_insert g Y))⟩
    intro j hj
    have paid := (a.cheap j hj).up (keep _ hj)
    refine ⟨paid.1, ?_⟩
    intro u hu
    by_cases hm : u ∈ V
    · exact buys _ (mem_image_of_mem _ hm) _ hj
    exact ((extra u hu hm j hj).lt paid).le
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hJ
  exact ⟨u, hu, A, keep, cur, buys⟩

theorem Docket.pool_witness (a : Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k) :
    ∃ i, FromPair v s P N i ∧ ∀ h ∈ C, v i h ≤ value v i (B s) := by
  obtain ⟨J, hJ, _, ⟨i, his, buy⟩, _⟩ := a.release
  have hi := a.release_out a.hv a.floor his hJ buy
  exact ⟨i, ⟨q, a.other, a.dominates a.choice.toInventory a.generic hi⟩,
    fun _ hc => ((a.floor i his _ hc).trans buy).trans (value_mono_of_nonnegative v a.hv i hJ)⟩

theorem Docket.riseD (a : Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k) : Rise v s N (B e) :=
  ⟨e, a.es, a.raises⟩

theorem Court.back (a : Court v C U S T X D Y R z k) (venue : Venue v C s P N X)
    (floor : Keeps v X N R) (riseD : Rise v s N D)
    (hg : g ∈ U) (hu : u ∈ insert g Y)
    (keep : Keeps v X R A) (cur : Freight X S ((insert g Y).erase u) A) (buys : Buys v X A D)
    (old : ∀ i ∉ X, Covers v C ((insert g Y).erase u) i (R i))
    (inner : Berth X T t (U.erase g) (Dual v C (insert u D) ((insert g Y).erase u)))
    (outer : ∀ i ∉ X, ∀ y ∈ D, Below v C k i {u,y}) : False := by
  obtain ⟨shape, hD, hQ⟩ := a.inlay hg
  have un := disjoint_right.mp hD hu
  have hK : (insert u D).card = 3 ∧ insert u D ⊆ C :=
    ⟨by rw [card_insert_of_notMem un, a.packet.1], insert_subset (shape.2 hu) a.packet.2⟩
  apply venue.swap a.nn a.generic a.split a.count a.initial cur floor keep riseD
    ⟨a.packet.1, subset_insert _ _⟩ (a.rest_shape hg) (a.inlay_head hg hu) hK
    (hQ.mono_right (erase_subset _ _))
    (disjoint_insert_right.mpr ⟨disjoint_right.mp hQ hu, a.sep.mono_left (erase_subset _ _)⟩)
    (disjoint_insert_right.mpr ⟨notMem_erase _ _, hD.symm.mono_left (erase_subset _ _)⟩)
    inner old
  intro i hi
  have pay := keep.guards old i hi
  refine ⟨pay.1, ?_, pay.2⟩
  apply insert_heads (test := fun K => value v i K ≤ value v i (A i)) un a.packet.1 (buys i hi)
  exact fun _ hy => ((outer i hi _ hy).lt ((a.cheap i hi).up (keep i hi))).le

#print axioms Court.back
#print axioms Court.front
#print axioms Docket.pool_witness
end EFXNPlusFive.FreeHole
