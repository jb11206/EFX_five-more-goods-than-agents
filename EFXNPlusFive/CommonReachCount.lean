import EFXNPlusFive.CommonReach
import EFXNPlusFive.CommonRemount

/-!
# Reached bare labels at the original or pre-creation prices

Use one representative physical label from each non-core reached packet.
The holder used in the count is the holder in a specified *comparison*
assignment, not necessarily the holder after a source shift. If at most
one core is reached, these distinct representatives exhaust the reached
rows. An acyclic comparison therefore exposes a real bare source.
-/
namespace EFXNPlusFive.CommonReach
open Finset CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear)
variable {I G : Type*} [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {Y Z : I → Prop} {d i j : I} {X : Finset I}
  {A V : I → Finset G} {C D : Finset G} {h : G}

/-- Prices at the comparison map V buy the sole potentially expensive
non-pool ticket, unless this ticket is itself reached. The latter
alternative is what allows a return to unraised old prices. -/
structure Comparison (v : I → G → ℝ) (h : G) (C D : Finset G)
    (A : I → Finset G) (d : I) (Y : I → Prop) (X : Finset I)
    (Z : I → Prop) (V : I → Finset G) : Prop where
  nn : ∀ i z, 0 ≤ v i z
  reach : Reach (Can v h D A d) Y d X
  unique : ∀ i j x, x ∈ A i → x ∈ A j → i = j
  allow : ∀ i, Z i → Y i
  occupied : ∀ i ∈ X, i ≠ d → Z i
  stock : ∀ j ∈ X, ¬ A j ⊆ C → ∃ i z, Z i ∧ z ∈ A j ∧ z ∉ C ∧ V i = {z}
  cap : ∀ i, Z i → v i h ≤ value v i (V i)
  paid : (∀ i, Z i → Heads v i D (value v i (V i))) ∨ ∃ l ∈ X, A l = D

def Two (A : I → Finset G) (C : Finset G) (X : Finset I) : Prop :=
  ∃ j ∈ X, ∃ k ∈ X, j ≠ k ∧ A j ⊆ C ∧ A k ⊆ C

namespace Comparison
variable (s : Comparison v h C D A d Y X Z V)
include s

omit [DecidableEq I] in
theorem enter (zi : Z i) (hj : j ∈ X) (price : value v i (V i) ≤ value v i (A j)) :
    i ∈ X ∧ i ≠ d := by
  apply s.reach.pull s.nn (s.allow _ zi) hj ((s.cap _ zi).trans price)
  exact s.paid.imp_left fun cap x hx => (cap i zi x hx).trans price

omit [DecidableEq I] in
theorem representative {z : G} (zi : Z i) (hj : j ∈ X) (hz : z ∈ A j)
    (bare : V i = {z}) : i ∈ X ∧ i ≠ d :=
  s.enter zi hj (mono_value s.nn i (by rw [bare]; exact singleton_subset_iff.mpr hz))

theorem exhaust (small : ¬ Two A C X) :
    ∀ i ∈ X.erase d, ∃ j ∈ X, ∃ z ∈ A j, z ∉ C ∧ V i = {z} := by
  classical
  let S := X.filter fun j => ¬ A j ⊆ C
  have bound : (X \ S).card ≤ 1 := by
    have mem (k : I) (hk : k ∈ X \ S) : k ∈ X ∧ A k ⊆ C := by
      obtain ⟨x,y⟩ := mem_sdiff.mp hk
      exact ⟨x,by_contra (fun no => y (mem_filter.mpr ⟨x,no⟩))⟩
    apply card_le_one.mpr
    intro i hi j hj
    exact by_contra fun ne => small ⟨i,(mem i hi).1,j,(mem j hj).1,
      ne,(mem i hi).2,(mem j hj).2⟩
  have rep (j : ↥S) : ∃ i z, Z i ∧ z ∈ A j ∧ z ∉ C ∧ V i = {z} :=
    s.stock _ (mem_filter.mp j.2).1 (mem_filter.mp j.2).2
  choose f g hf using rep
  have inj : Function.Injective f := by
    intro j k eq
    have he := (hf j).2.2.2
    rw [eq,(hf k).2.2.2,singleton_inj] at he
    exact Subtype.ext (s.unique _ _ (g j) (hf j).2.1 (he ▸ (hf k).2.1))
  have sub : S.attach.image f ⊆ X.erase d := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    have h' := s.representative (hf j).1 (mem_filter.mp j.2).1 (hf j).2.1 (hf j).2.2.2
    exact mem_erase.mpr ⟨h'.2,h'.1⟩
  have all : S.attach.image f = X.erase d := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ inj,card_attach,card_erase_of_mem s.reach.start]
    have count := card_sdiff_add_card_eq_card (show S ⊆ X from filter_subset _ _)
    omega
  intro i hi
  rw [← all] at hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact ⟨j,(mem_filter.mp j.2).1,g j,(hf j).2⟩

theorem contains_core : ∃ j ∈ X, A j ⊆ C := by
  classical
  by_contra none
  have rep (j : ↥X) : ∃ i z, Z i ∧ z ∈ A j ∧ z ∉ C ∧ V i = {z} :=
    s.stock _ j.2 (fun inside => none ⟨j,j.2,inside⟩)
  choose f g hf using rep
  have inj : Function.Injective f := by
    intro j k eq
    have he := (hf j).2.2.2
    rw [eq,(hf k).2.2.2,singleton_inj] at he
    exact Subtype.ext (s.unique _ _ (g j) (hf j).2.1 (he ▸ (hf k).2.1))
  have sub : X.attach.image f ⊆ X.erase d := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    have h' := s.representative (hf j).1 j.2 (hf j).2.1 (hf j).2.2.2
    exact mem_erase.mpr ⟨h'.2,h'.1⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ inj,card_attach] at count
  exact not_lt_of_ge count (card_erase_lt_of_mem s.reach.start)

theorem bare_source (small : ¬ Two A C X) (nonempty : ∃ i ∈ X, i ≠ d)
    (clear : Clear (OnSide Z (Arc v V))) :
    ∃ i, Z i ∧ (∀ l, Z l → value v l (V i) ≤ value v l (V l)) ∧
      ∃ j ∈ X, ∃ z ∈ A j, z ∉ C ∧ V i = {z} := by
  obtain ⟨l,hl,ld⟩ := nonempty
  obtain ⟨i,hi,src⟩ := clear (X.erase d) ⟨l,mem_erase.mpr ⟨ld,hl⟩⟩
  obtain ⟨id',ix⟩ := mem_erase.mp hi
  have zi := s.occupied _ ix id'
  obtain ⟨j,hj,z,hz,zc,bare⟩ := s.exhaust small _ hi
  refine ⟨i,zi,?_,j,hj,z,hz,zc,bare⟩
  intro k zk
  apply le_of_not_gt
  intro want
  have sub : V i ⊆ A j := by rw [bare]; exact singleton_subset_iff.mpr hz
  obtain ⟨h₁,h₂⟩ := s.enter zk hj (want.le.trans (mono_value s.nn k sub))
  exact src k (mem_erase.mpr ⟨h₂,h₁⟩) ⟨zk,zi,want⟩

end Comparison
#print axioms Comparison.bare_source
#print axioms Comparison.contains_core
end EFXNPlusFive.CommonReach
