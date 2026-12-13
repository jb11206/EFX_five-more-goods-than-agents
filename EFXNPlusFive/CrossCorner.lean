import EFXNPlusFive.CrossMenu

/-!
# Substituting a dearer endpoint at a common Y menu

The exterior assignment in the test is the one that actually won the
menu, not the original pair assignment. The old assignment is used only
to transfer the head and reserve bills along the pointwise improvement.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t h p α : I} {R A : I → Finset G} {k z g u x y b l m : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]


theorem Court.corner (a : Court v C U S T X D Y R z k)
    (hg : g ∈ U) (hu : u ∈ insert g Y)
    (cur : Freight X S ((insert g Y).erase u) A) (keep : Keeps v X R A)
    (old : ∀ j ∉ X, Covers v C ((insert g Y).erase u) j (R j))
    (low : ∀ j ∈ X, ∀ y ∈ (insert g Y).erase u,
      Below v C z j (((insert g Y).erase u).erase y))
    (hi : i ∈ X) (off : Away v C U S T X g i) :
    ∀ y ∈ insert u D, Below v C z i ((insert u D).erase y) := by
  obtain ⟨j, hj, sep, support⟩ := off
  obtain ⟨shape, hD, hQ⟩ := a.inlay hg
  have un := disjoint_right.mp hD hu
  have hK : (insert u D).card = 3 ∧ insert u D ⊆ C :=
    ⟨by rw [card_insert_of_notMem un, a.packet.1], insert_subset (shape.2 hu) a.packet.2⟩
  have sepQ : Disjoint (U.erase g) (insert u D) := disjoint_insert_right.mpr
    ⟨disjoint_right.mp hQ hu, a.sep.mono_left (erase_subset _ _)⟩
  have sepJ : Disjoint (insert u D) ((insert g Y).erase u) := disjoint_insert_left.mpr
    ⟨notMem_erase _ _, hD.mono_right (erase_subset _ _)⟩
  intro y hy
  exact a.retained_pair cur (a.rest_shape hg)
    ⟨by rw [card_erase_of_mem hy, hK.1], (erase_subset _ _).trans hK.2⟩ (a.inlay_head hg hu)
    (hQ.mono_right (erase_subset _ _)) (sepJ.mono_left (erase_subset _ _))
    (sepQ.symm.mono_left (erase_subset _ _)) hi hj sep (support.at a.cost) low
    (fun _ ht => ⟨keep.guards old _ ht, (a.live _ ht).2.trans (keep _ ht)⟩)

theorem Court.supported_Y (a : Court v C U S T X D Y R z k)
    (hg : g ∈ U) (cur : Freight X S Y A) (keep : Keeps v X R A)
    (hi : i ∈ X) (off : Away v C U S T X g i) :
    ∀ y ∈ insert g D, Below v C z i ((insert g D).erase y) := by
  have he : (insert g Y).erase g = Y := erase_insert (disjoint_left.mp a.sepY hg)
  exact a.corner hg (mem_insert_self _ _) (by rwa [he]) keep
    (by rw [he]; exact fun _ ht => (a.live _ ht).1)
    (by rw [he]; exact fun _ ht _ hy => a.pool_heads ht hy) hi off

theorem Court.beat (a : Court v C U S T X D Y R z k)
    (hg : g ∈ U) (alt : ∀ i ∈ X, ∃ u ∈ U, Away v C U S T X u i ∧ v i g ≤ v i u)
    (cur : Freight X S Y A) (keep : Keeps v X R A) (hi : i ∈ X) :
    ∀ y ∈ insert g D, Below v C z i ((insert g D).erase y) := by
  obtain ⟨u, hu, off, hgu⟩ := alt i hi
  have low := a.supported_Y hu cur keep hi off
  have huD := disjoint_left.mp a.sep hu
  have hgD := disjoint_left.mp a.sep hg
  have hbase := low _ (mem_insert_self _ _)
  rw [erase_insert huD] at hbase
  apply insert_heads hgD a.packet.1 hbase
  intro h hh
  obtain ⟨y, hy⟩ := card_eq_one.mp
    (show (D.erase h).card = 1 by rw [card_erase_of_mem hh, a.packet.1])
  have hm : y ∈ D.erase h := by rw [hy]; simp
  have hn := mem_erase.mp hm
  have hyu : u ≠ y := fun e => huD (e.symm ▸ hn.2)
  have hhu : u ≠ h := fun e => huD (e.symm ▸ hh)
  have hhg : g ≠ h := fun e => hgD (e.symm ▸ hh)
  have h1 := low y (mem_insert_of_mem hn.2)
  have he : D.erase y = {h} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hn.1.symm, hh⟩))
    (by rw [card_erase_of_mem hn.2, a.packet.1, card_singleton])).symm
  rw [erase_insert_of_ne hyu, he] at h1
  apply h1.down
  rw [pair_price _ _ hhg, pair_price _ _ hhu]
  exact add_le_add_left hgu _

theorem Court.inside_back (a : Court v C U S T X D Y R z k)
    (hg : g ∈ U) (support : ∃ i ∈ X, Clears v C S i (U.erase g))
    (alt : ∀ i ∈ X, ∃ u ∈ U, Away v C U S T X u i ∧ v i g ≤ v i u)
    (cur : Freight X S Y A) (keep : Keeps v X R A) :
    ∃ t, Berth X T t (U.erase g) (Dual v C (insert g D) Y) := by
  obtain ⟨t, berth⟩ := a.berth support
  refine ⟨t, berth.map ?_⟩
  intro i hi B pay
  exact ⟨pay.1, (floor_bill (pay.at a.cost) (a.beat hg alt cur keep hi)).1.2,
    (floor_bill (pay.at a.cost) (fun _ hy => a.pool_heads hi hy)).1.2⟩

#print axioms Court.corner
#print axioms Court.inside_back
end EFXNPlusFive.FreeHole
