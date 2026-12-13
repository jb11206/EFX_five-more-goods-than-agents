import EFXNPlusFive.SinglesFirst

/-! Once Y is seated, the two active rows in the inner set can
be tested against every physical head of D+a. A lower support is
replaced by its strictly dearer opposite only for this price test. -/
namespace EFXNPlusFive.FreeHole.Singles
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]
    {v : I → G → ℝ} {C S T U D Y Q K J : Finset G} {X P : Finset I}
    {N R A : I → Finset G} {s p i j t : I} {z k x y d l m a b c f g : G}

namespace Table
variable (w : Table v C S T X s p N U D Y z x y d l m a b c P R k)
include w

theorem ytest (cur : Freight X S Y A) (keep : Keeps v X R A)
    (hQ : Q.card = 2 ∧ Q ⊆ C) (hK : K.card = 2 ∧ K ⊆ C)
    (hQY : Disjoint Q Y) (hKY : Disjoint K Y) (hKQ : Disjoint K Q)
    (hi : i ∈ X) (hj : j ∈ X) (sep : ¬ Parallel (jGraph v C S T) X i j)
    (hq : Covers v C U j Q) : Below v C z i K := by
  intro hk
  obtain ⟨hj',seats⟩ := w.ct.joint hi hj sep
  have localBill (u) (hu : u ∈ X) (B) (h : AtFloor v C z u B) :
      JointBill v C Y z u B := floor_bill h (fun _ hg => w.ct.pool_heads hu hg)
  exact cur.pad_test w.ct.nn w.ct.count w.ct.no w.ct.no4 w.ct.split w.ct.cost
    (admit_self w.ct.pool.2 (by rw [w.ct.pool.1]; decide))
    (admit_pair hQ.2 hQ.1) (admit_pair hK.2 hK.1) hQY hKY hKQ hi hj' seats
    (fun _ hu _ hg => localBill _ hu _ ((mem_jGraph.mp hg).2.at w.ct.cost))
    (localBill _ hi _ hk) (localBill _ hj _ ((w.ct.charge _ hj _ hq).at w.ct.cost))
    (fun u hu => (w.ct.live _ hu).up (keep u hu))

theorem yheads (cur : Freight X S Y A) (keep : Keeps v X R A)
    (hi : i ∈ X) : ∀ g ∈ ({x,d,a} : Finset G), Below v C z i (({x,d,a} : Finset G).erase g) := by
  apply head3 (B := Below v C z i) (by simp [w.facts])
  all_goals
    rcases w.sg.sides.all _ hi with h | h
  · have hb : Below v C z i {d,b} := w.ytest cur keep
      (by simp [w.facts,insert_subset]) (by simp [w.facts,insert_subset])
      (by simp [w.sg.pool,w.facts]) (by simp [w.sg.pool,w.facts]) (by simp [w.facts])
      hi w.position.1 (fun he => w.sg.sides.apart (w.ct.low.trans hi h he)) w.right_high
    apply hb.down
    rw [pair_price _ _ (by simp [w.facts]),pair_price _ _ (by simp [w.facts])]
    exact add_le_add_right (w.sg.leftOrder _ hi h).le _
  · exact w.ytest cur keep
      (by simp [w.facts,insert_subset]) (by simp [w.facts,insert_subset])
      (by simp [w.sg.pool,w.facts]) (by simp [w.sg.pool,w.facts]) (by simp [w.facts])
      hi w.sg.sides.first (fun he => w.sg.sides.apart (w.ct.low.trans hi he.symm h.symm)) w.left_high
  · have hb : Below v C z i {x,b} := w.ytest cur keep
      (by simp [w.facts,insert_subset]) (by simp [w.facts,insert_subset])
      (by simp [w.sg.pool,w.facts]) (by simp [w.sg.pool,w.facts]) (by simp [w.facts])
      hi w.position.1 (fun he => w.sg.sides.apart (w.ct.low.trans hi h he)) w.right_high
    apply hb.down
    rw [pair_price _ _ (by simp [w.facts]),pair_price _ _ (by simp [w.facts])]
    exact add_le_add_right (w.sg.leftOrder _ hi h).le _
  · exact w.ytest cur keep
      (by simp [w.facts,insert_subset]) (by simp [w.facts,insert_subset])
      (by simp [w.sg.pool,w.facts]) (by simp [w.sg.pool,w.facts]) (by simp [w.facts])
      hi w.sg.sides.first (fun he => w.sg.sides.apart (w.ct.low.trans hi he.symm h.symm)) w.left_high
  · exact w.ytest cur keep
      (by simp [w.facts,insert_subset]) (by simp [w.facts,insert_subset])
      (by simp [w.sg.pool,w.facts]) (by simp [w.sg.pool,w.facts]) (by simp [w.facts])
      hi w.position.1 (fun he => w.sg.sides.apart (w.ct.low.trans hi h he)) w.right_high
  exact w.ytest cur keep
    (by simp [w.facts,insert_subset]) (by simp [w.facts,insert_subset])
    (by simp [w.sg.pool,w.facts]) (by simp [w.sg.pool,w.facts]) (by simp [w.facts])
    hi w.sg.sides.first (fun he => w.sg.sides.apart (w.ct.low.trans hi he.symm h.symm)) w.left_high

theorem y_exit (cur : Freight X S Y A) (keep : Keeps v X R A)
    (buyD : Buys v X A D) (buyA : Buys v X A {d,a}) : False := by
  have dock : Berth X T s {b,c} (Dual v C {x,d,a} Y) := by
    apply (w.left_berth w.left_high).map
    intro i hi K hk
    exact ⟨hk.1,(w.cover_below hk hi (w.yheads cur keep hi)).1.2,
      (w.cover_below hk hi (fun _ hg => w.ct.pool_heads hi hg)).1.2⟩
  have offer := fun i hi => (w.ct.live i hi).1
  apply w.vn.swap w.ct.nn w.ct.generic w.ct.split w.ct.count w.ct.initial cur w.keep keep w.rise
    ⟨w.ct.packet.1,by simp [w.sg.newPair,insert_subset]⟩
    (by simp [w.facts,insert_subset]) w.ct.pool (by simp [w.facts,insert_subset])
    (by simp [w.sg.pool,w.facts]) (by simp [w.facts]) (by simp [w.sg.pool,w.facts])
    dock offer
  intro i hi
  refine ⟨(keep.guards offer _ hi).1,?_,(keep.guards offer _ hi).2⟩
  have hxd := buyD _ hi
  rw [w.sg.newPair] at hxd
  exact head3 (B := fun L => value v i L ≤ value v i (A i)) (by simp [w.facts])
    (buyA _ hi) (((w.xa hi).lt (w.ct.cheap _ hi)).le.trans (keep _ hi)) hxd

theorem second :
    ∃ A, Keeps v X R A ∧ Freight X S {d,a} A ∧ Buys v X A Y ∧ Rise v s N {d,a} := by
  obtain ⟨B,base,cur,buy⟩ := w.first
  have held := base.guards (fun _ hi => (w.ct.live _ hi).1)
  obtain ⟨A,keep,⟨e,b⟩ | ⟨e,b⟩⟩ := w.vn.press_menu w.ct.nn w.ct.split cur
    (by simp [w.facts,insert_subset]) (show ({d,a} : Finset G).card = 2 ∧ {d,a} ⊆ C by
      simp [w.facts,insert_subset]) w.ct.pool (by simp [w.facts])
    (by simp [w.sg.pool,w.facts]) (by simp [w.sg.pool,w.facts])
    (by simp [w.sg.oldPool,w.sg.triple,insert_subset])
    (by simp [w.sg.oldPool,w.sg.triple,insert_subset])
    (w.y_bill (w.left_berth w.left_high)) held
  · exact (w.y_exit e (base.trans keep) (keep.buys buy) b).elim
  have ne : Y ≠ {d,a} := by
    intro eq
    have h := w.ct.pool.1
    simp [eq,w.facts] at h
  exact ⟨A,base.trans keep,e,b,w.vn.rise w.ct.generic cur e (w.keep.trans base)
    keep (by simp [w.facts]) ne⟩

end Table
#print axioms Table.y_exit
#print axioms Table.second
end EFXNPlusFive.FreeHole.Singles
