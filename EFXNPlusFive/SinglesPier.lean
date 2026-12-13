import EFXNPlusFive.SinglesTable

/-! Two compatible inner payments force price cuts throughout the exterior. -/
namespace EFXNPlusFive.FreeHole.Singles
open Finset Matching VacantMenu

variable {I G : Type*} [DecidableEq G] [DecidableEq I] [Fintype I] [Fintype G]
    {v : I → G → ℝ} {C S T U D Y Q K J : Finset G} {X P : Finset I}
    {N R A : I → Finset G} {s p i j t : I} {z k x y d l m a b c f g : G}

structure Pier (v : I → G → ℝ) (C U S T : Finset G) (X : Finset I) (Q K : Finset G) : Prop where
  first : Q.card = 2 ∧ Q ⊆ C
  second : K.card = 2 ∧ K ⊆ C
  apart : Disjoint Q K
  arms : ∃ i ∈ X, ∃ j ∈ X, ¬Parallel (jGraph v C S T) X i j ∧
    Covers v C U i Q ∧ Covers v C U j K

namespace Pier
variable (h : Pier v C U S T X Q K)
include h
omit [Fintype I] in
theorem pair (ct : Court v C U S T X D Y R z k) (hc : J.card = 2 ∧ J ⊆ C)
    (d1 : Disjoint Q J) (d2 : Disjoint K J)
    (ht : t ∉ X) : Below v C k t J := by
  obtain ⟨i,hi,j,hj,sep,pi,pj⟩ := h.arms
  exact ct.pair_L h.second h.first hc d2 d1 h.apart hi hj sep
    ((ct.charge _ hi _ pi).at ct.reserve) ((ct.charge _ hj _ pj).at ct.reserve) ht

omit [Fintype I] in
theorem triple (ct : Court v C U S T X D Y R z k) (hc : J.card = 3 ∧ J ⊆ C)
    (d1 : Disjoint Q J) (d2 : Disjoint K J)
    (inner : ∀ i ∈ X, ∀ g ∈ J, Below v C z i (J.erase g))
    (ht : t ∉ X) : Below v C k t J := by
  obtain ⟨i,hi,j,hj,sep,pi,pj⟩ := h.arms
  apply ct.triple_L h.second h.first ⟨by rw [hc.1]; decide,hc.2⟩ d2 d1 h.apart hi hj sep
    (ct.charge _ hi _ pi) (ct.charge _ hj _ pj) inner _ ht
  intro u hu g hg
  exact h.pair ct ⟨by rw [card_erase_of_mem hg,hc.1],(erase_subset _ _).trans hc.2⟩
    (d1.mono_right (erase_subset _ _)) (d2.mono_right (erase_subset _ _)) hu
end Pier

namespace Table
variable (w : Table v C S T X s p N U D Y z x y d l m a b c P R k)
include w

theorem xc : Covers v C U p {x,c} := by
  have h := w.sg.large p w.sg.sides.first y (by rw [w.sg.pool]; simp)
  apply Covers.grow w.sg.left.charge
  rw [pair_price _ _ (by simp [w.facts]),pair_price _ _ (by simp [w.facts])]
  exact add_le_add_right h.le _

theorem dc : Covers v C U s {d,c} := by
  have h := w.sg.large s w.position.1 l (by rw [w.sg.pool]; simp)
  apply Covers.grow w.sg.right.charge
  rw [pair_price _ _ (by simp [w.facts]),pair_price _ _ (by simp [w.facts])]
  exact add_le_add_right h.le _

theorem one : Pier v C U S T X {x,c} {d,l} :=
  ⟨by simp [w.facts,insert_subset],w.sg.right.pair,by simp [w.facts],
    p,w.sg.sides.first,s,w.sg.sides.second,w.sg.sides.apart,w.xc,w.sg.right.charge⟩

theorem two : Pier v C U S T X {x,y} {d,c} :=
  ⟨w.sg.left.pair,by simp [w.facts,insert_subset],by simp [w.facts],
    p,w.sg.sides.first,s,w.sg.sides.second,w.sg.sides.apart,w.sg.left.charge,w.dc⟩

theorem three : Pier v C U S T X {b,c} {d,l} :=
  ⟨by simp [w.facts,insert_subset],w.sg.right.pair,by simp [w.facts],
    p,w.sg.sides.first,s,w.sg.sides.second,w.sg.sides.apart,w.left_high,w.sg.right.charge⟩

theorem xa (ht : t ∉ X) : Below v C k t {x,a} :=
  w.three.pair w.ct (by simp [w.facts,insert_subset]) (by simp [w.facts]) (by simp [w.facts]) ht

theorem xm (ht : t ∉ X) : Below v C k t {x,m} :=
  w.ct.arm_pair w.sg.right (by simp [w.facts,insert_subset])
    (by simp [w.sg.triple,w.facts]) (by simp [w.facts]) ht

theorem dm (ht : t ∉ X) : Below v C k t {d,m} :=
  w.ct.arm_pair w.sg.left (by simp [w.facts,insert_subset])
    (by simp [w.sg.triple,w.facts]) (by simp [w.facts]) ht

theorem inner_mix (hf : f = a ∨ f = b) (hi : i ∈ X) (hg : g ∈ Y) : Below v C z i {f,g} := by
  rcases hf with rfl | rfl
  · exact w.sg.mixA i hi g hg
  exact w.sg.mixB i hi g hg

theorem outer_mix (hf : f = a ∨ f = b) (hi : i ∉ X) (hg : g ∈ Y) : Below v C k i {f,g} := by
  rw [w.sg.pool] at hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · exact w.one.pair w.ct (by rcases hf with rfl | rfl <;> simp [w.facts,insert_subset])
      (by rcases hf with rfl | rfl <;> simp [w.facts])
      (by rcases hf with rfl | rfl <;> simp [w.facts]) hi
  · exact w.two.pair w.ct (by rcases hf with rfl | rfl <;> simp [w.facts,insert_subset])
      (by rcases hf with rfl | rfl <;> simp [w.facts])
      (by rcases hf with rfl | rfl <;> simp [w.facts]) hi
  exact w.one.pair w.ct (by rcases hf with rfl | rfl <;> simp [w.facts,insert_subset])
    (by rcases hf with rfl | rfl <;> simp [w.facts])
    (by rcases hf with rfl | rfl <;> simp [w.facts]) hi

end Table
#print axioms Pier.triple
#print axioms Table.outer_mix
end EFXNPlusFive.FreeHole.Singles
