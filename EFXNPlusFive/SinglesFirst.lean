import EFXNPlusFive.SinglesCharge

/-! The first Pareto choice leaves precisely Y seated at exterior
prices buying the original D as well as all retained prices. -/
namespace EFXNPlusFive.FreeHole.Singles
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]
    {v : I → G → ℝ} {C S T U D Y Q K J : Finset G} {X P : Finset I}
    {N R A : I → Finset G} {s p i j t : I} {z k x y d l m a b c f g : G}

abbrev Offered (v : I → G → ℝ) (C S T : Finset G) (X : Finset I)
    (K : Finset G) (A : I → Finset G) (J : Finset G) : Prop :=
  (J.card = 3 ∧ J ⊆ C) ∧ Disjoint K J ∧
    (∀ i ∉ X, Covers v C J i (A i)) ∧
    ∃ Q t, (Q.card = 2 ∧ Q ⊆ C) ∧ Disjoint Q K ∧ Disjoint Q J ∧
      Berth X T t Q (Total v C S J)

namespace Table
variable (w : Table v C S T X s p N U D Y z x y d l m a b c P R k)
include w

theorem offer_Y : Offered v C S T X D R Y :=
  ⟨w.ct.pool,w.ct.arms,fun _ hi => (w.ct.live _ hi).1,{b,c},s,
    by simp [w.facts,insert_subset],by simp [w.sg.newPair,w.facts],by simp [w.sg.pool,w.facts],
    w.y_bill (w.left_berth w.left_high)⟩

theorem offer_Z : Offered v C S T X D R (insert a (Y.erase m)) :=
  ⟨w.jshape (Or.inl rfl) w.my,by simp [w.sg.newPair,w.sg.pool,w.facts,erase_insert_of_ne],
    fun _ hi => w.jouter (Or.inl rfl) w.my hi,{b,c},s,by simp [w.facts,insert_subset],
    by simp [w.sg.newPair,w.facts],by simp [w.sg.pool,w.facts,erase_insert_of_ne],
    w.total_below (w.left_berth w.left_high) (fun _ hi => w.jinner (Or.inl rfl) w.my hi)⟩

theorem direct (hf : f = a ∨ f = b) (cheap : Buys v X R (insert f (Y.erase m))) :
    ∃ A, Keeps v X R A ∧ Freight X S Y A ∧ Buys v X A D := by
  have offer (J) (hj : J ∈ ({Y} : Finset (Finset G))) : Offered v C S T X D R J := by
    rw [mem_singleton] at hj; rw [hj]; exact w.offer_Y
  obtain ⟨A,keep,⟨cur,buy⟩ | ⟨J,hJ,cur,buy⟩⟩ :=
    w.vn.menu w.ct.nn w.ct.split w.ct.initial w.ct.packet offer
  · exact (w.release_first hf keep (buy Y (mem_singleton_self _)) (keep.buys cheap) cur).elim
  rw [mem_singleton] at hJ; subst J
  exact ⟨A,keep,cur,buy⟩

theorem first :
    ∃ A, Keeps v X R A ∧ Freight X S Y A ∧ Buys v X A D := by
  by_cases ha : Buys v X R (insert a (Y.erase m))
  · exact w.direct (Or.inl rfl) ha
  by_cases hb : Buys v X R (insert b (Y.erase m))
  · exact w.direct (Or.inr rfl) hb
  let Z := insert a (Y.erase m)
  have offer (J) (hj : J ∈ ({Y,Z} : Finset (Finset G))) : Offered v C S T X D R J := by
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact w.offer_Y
    exact w.offer_Z
  obtain ⟨A,keep,⟨cur,buy⟩ | ⟨J,hJ,cur,buy⟩⟩ :=
    w.vn.menu w.ct.nn w.ct.split w.ct.initial w.ct.packet offer
  · exact (w.release_first (Or.inl rfl) keep (buy Y (by simp)) (buy Z (by simp)) cur).elim
  simp only [mem_insert,mem_singleton] at hJ
  rcases hJ with rfl | rfl
  · exact ⟨A,keep,cur,buy⟩
  exact (w.z_exit ha hb keep cur buy).elim

end Table
#print axioms Table.first
end EFXNPlusFive.FreeHole.Singles
