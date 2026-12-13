import EFXNPlusFive.CrossSupport
import EFXNPlusFive.FreeDocket

/-!
# The physical pair of opposite arms

The new pair is x+b, the pool is y+l+m, and the funded arms are
x+y and b+l. A U-complement supported away from both arm rows
admits all the initial low-pair and mixed-head cuts on the exterior.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t h p α : I} {R A : I → Finset G} {k z g u x y b l m : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]

def Away (v : I → G → ℝ) (C U S T : Finset G) (X : Finset I) (g : G) (i : I) : Prop :=
  ∃ j ∈ X, ¬ Parallel (jGraph v C S T) X i j ∧ Clears v C S j (U.erase g)

structure Fork (v : I → G → ℝ) (C U S T : Finset G) (X : Finset I)
    (D Y : Finset G) (R : I → Finset G) (z k : G) (p α : I) (x y b l m : G) : Prop
    extends Court v C U S T X D Y R z k where
  left : Arm v C U X p {x,y}
  right : Arm v C U X α {b,l}
  separate : Disjoint ({x,y} : Finset G) {b,l}
  over : D = {x,b}
  residue : Y = insert y {l,m}
  yl : y ≠ l
  ym : y ≠ m
  lm : l ≠ m

omit [DecidableEq I] in
theorem Court.rest_shape (a : Court v C U S T X D Y R z k) (hg : g ∈ U) :
    (U.erase g).card = 2 ∧ U.erase g ⊆ C :=
  ⟨by rw [card_erase_of_mem hg, a.retained.1], (erase_subset _ _).trans a.retained.2⟩

theorem Court.arm_mixed (a : Court v C U S T X D Y R z k) (arm : Arm v C U X i Q)
    (hg : g ∈ U) (ha : Away v C U S T X g i)
    (hc : u ∈ C) (hn : u ∉ U) (hu : u ∉ Q)
    (ht : t ∉ X) : Below v C k t {g,u} := by
  obtain ⟨j, hj, sep, support⟩ := ha
  have hgu : g ≠ u := fun h => hn (h ▸ hg)
  have hgc := a.retained.2 hg
  have hgn := disjoint_right.mp arm.apart hg
  exact a.pair_L (a.rest_shape hg) arm.pair
    ⟨card_pair hgu, insert_subset hgc (singleton_subset_iff.mpr hc)⟩
    (by simp [hn]) (by simp [hu, hgn]) (arm.apart.mono_right (erase_subset _ _))
    arm.place hj sep ((a.charge _ arm.place _ arm.charge).at a.reserve)
    (support.at a.reserve) ht

theorem Fork.outer_mixed (a : Fork v C U S T X D Y R z k p α x y b l m)
    (hg : g ∈ U) (hp : Away v C U S T X g p) (ha : Away v C U S T X g α)
    (hc : u ∈ C) (hn : u ∉ U) (ht : t ∉ X) : Below v C k t {g,u} := by
  by_cases hm : u ∈ ({x,y} : Finset G)
  · exact a.arm_mixed a.right hg ha hc hn (disjoint_left.mp a.separate hm) ht
  exact a.arm_mixed a.left hg hp hc hn hm ht

omit [DecidableEq I] in
theorem Fork.last (a : Fork v C U S T X D Y R z k p α x y b l m) : m ∈ Y := by rw [a.residue]; simp

theorem Fork.extreme (a : Fork v C U S T X D Y R z k p α x y b l m) {u : G}
    (hu : u ∈ D) (ht : t ∉ X) : Below v C k t {m,u} := by
  have hm := a.last
  have hmu : m ≠ u := fun h => disjoint_right.mp a.arms hm (h.symm ▸ hu)
  have hpair : ({m,u} : Finset G).card = 2 ∧ ({m,u} : Finset G) ⊆ C :=
    ⟨card_pair hmu, insert_subset (a.pool.2 hm) (singleton_subset_iff.mpr (a.packet.2 hu))⟩
  have hdis : Disjoint ({m,u} : Finset G) U := by
    simp [disjoint_right.mp a.sepY hm, disjoint_right.mp a.sep hu]
  have hn : m ∉ D := disjoint_right.mp a.arms hm
  rw [a.over] at hu hn
  have hmx : m ≠ x := fun h => hn (h.symm ▸ mem_insert_self _ _)
  have hmb : m ≠ b := fun h => hn (h.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  rcases mem_insert.mp hu with h | h
  · have hx : u ∉ ({b,l} : Finset G) :=
      disjoint_left.mp a.separate (h.symm ▸ mem_insert_self _ _)
    exact a.arm_pair a.right hpair hdis (by simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨by simp [hmb, a.lm.symm], hx⟩) ht
  have hu' := mem_singleton.mp h
  have hx : u ∉ ({x,y} : Finset G) :=
    disjoint_right.mp a.separate (hu'.symm ▸ mem_insert_self _ _)
  exact a.arm_pair a.left hpair hdis (by simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨by simp [hmx, a.ym.symm], hx⟩) ht

omit [DecidableEq I] in
theorem Fork.avoid (a : Fork v C U S T X D Y R z k p α x y b l m)
    (hu : u ∈ Y) (hne : u ≠ m) :
    Disjoint ({x,y} : Finset G) (Y.erase u) ∨ Disjoint ({b,l} : Finset G) (Y.erase u) := by
  have hx : x ∉ Y := disjoint_left.mp a.arms (by rw [a.over]; exact mem_insert_self _ _)
  have hb : b ∉ Y := disjoint_left.mp a.arms
    (by rw [a.over]; exact mem_insert_of_mem (mem_singleton_self _))
  rw [a.residue, mem_insert, mem_insert, mem_singleton] at hu
  rcases hu with h | h | h
  · subst u; left; simp [hx]
  · subst u; right; simp [hb]
  exact (hne h).elim

theorem Fork.side_low (a : Fork v C U S T X D Y R z k p α x y b l m)
    (hu : u ∈ Y) (hne : u ≠ m) (ht : t ∉ X) : Below v C k t (Y.erase u) := by
  have hp : (Y.erase u).card = 2 ∧ Y.erase u ⊆ C :=
    ⟨by rw [card_erase_of_mem hu, a.pool.1], (erase_subset _ _).trans a.pool.2⟩
  have hsep := a.sepY.symm.mono_left (erase_subset u Y)
  rcases a.avoid hu hne with h | h
  · exact a.arm_pair a.left hp hsep h.symm ht
  exact a.arm_pair a.right hp hsep h.symm ht

section Build
variable [Fintype I] {P E Z : Finset I} {N B W : I → Finset G} {f : I → G}
  {s r e q w : I} {d : G}

theorem Docket.fork (a : Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k) :
    Fork v C U (outerS v C U X) (X.biUnion (headS v C U)) X (B e) (B s) R z k p α x y b l m := by
  have n := a.choice.toInventory
  have hsplit : Disjoint ({x,y} : Finset G) {b,l} := by
    rw [← a.left_pair]; exact a.split.mono_right (by simp)
  exact ⟨a.court n a.generic a.clear a.hv a.floor a.mark a.top a.h8 a.no a.no4,
    a.left_arm n a.floor, a.other_arm n a.floor a.hu, hsplit,
    a.new_pair, a.new_pool, fun h => a.yL (h.symm ▸ mem_insert_self _ _),
    fun h => a.yL (h.symm ▸ mem_insert_of_mem (mem_singleton_self _)), a.distinctLabels⟩

end Build
#print axioms Fork.outer_mixed
#print axioms Fork.extreme
#print axioms Docket.fork
end EFXNPlusFive.FreeHole
