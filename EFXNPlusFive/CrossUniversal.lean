import EFXNPlusFive.CrossCorner

/-!
# A U-complement cannot be supported in two different inner classes

An arbitrary seat can then be paired with a genuine independent
supporter. The common menu can retain neither the old pair nor any
of the exceptional triples. This discharges the universal branch
without assumptions on which original label supplied the new pair.
-/

namespace EFXNPlusFive.FreeHole
open Finset Matching VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C D J K Q S T U V Y : Finset G}
    {X : Finset I} {i j t h p α : I} {R A : I → Finset G} {k z g u x y b l m : G}
    [DecidableEq G] [DecidableEq I] [Fintype G]


theorem Fork.old_head (a : Fork v C U S T X D Y R z k p α x y b l m) (h : Across v C U S T X Y z p α g)
    (hu : u ∈ insert g Y) (hi : i ∉ X) :
    Covers v C ((insert g Y).erase u) i (R i) := by
  by_cases he : u = g
  · subst u
    rw [erase_insert (disjoint_left.mp a.sepY h.member)]
    exact (a.live i hi).1
  rw [erase_insert_of_ne (Ne.symm he)]
  exact ⟨(a.live i hi).1.1, a.change_live h ((mem_insert.mp hu).resolve_left he) hi⟩

theorem Fork.extra_head (a : Fork v C U S T X D Y R z k p α x y b l m) (h : Across v C U S T X Y z p α g)
    (hu : u ∈ insert g Y) (hne : u ∉ ({g,m} : Finset G)) (hi : i ∉ X) :
    Below v C k i ((insert g Y).erase u) := by
  have he : u ≠ g := fun e => hne (e.symm ▸ mem_insert_self _ _)
  rw [erase_insert_of_ne (Ne.symm he)]
  exact a.change_L h ((mem_insert.mp hu).resolve_left he)
    (fun e => hne (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))) hi

theorem Fork.back_L (a : Fork v C U S T X D Y R z k p α x y b l m) (h : Across v C U S T X Y z p α g)
    (hu : u ∈ ({g,m} : Finset G)) (hi : i ∉ X) {d : G} (hd : d ∈ D) :
    Below v C k i {u,d} := by
  rw [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact a.outer_mixed h.member h.left h.right (a.packet.2 hd) (disjoint_right.mp a.sep hd) hi
  exact a.extreme hd hi

variable [Fintype I] {P E Z : Finset I} {N B W : I → Finset G} {f : I → G}
  {s r e q w : I} {d : G}

theorem Fork.no_universal (a : Fork v C U S T X D Y R z k p α x y b l m) (venue : Venue v C s P N X)
    (witnessY : ∃ i, FromPair v s P N i ∧ ∀ h ∈ C, v i h ≤ value v i Y)
    (floor : Keeps v X N R) (riseD : Rise v s N D)
    (h : Universal v C U S T X g) : False := by
  have r := a.across h
  have support : ∃ i ∈ X, Clears v C S i (U.erase g) := by
    obtain ⟨i, hi, _, hpay⟩ := r.left
    exact ⟨i, hi, hpay⟩
  have exc : ({g,m} : Finset G) ⊆ insert g Y :=
    insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem a.last))
  obtain ⟨u, hu, A, keep, cur, buys⟩ := a.front venue witnessY h.1 support exc
    (fun _ hi => a.universal_heads h hi) (fun _ he _ hi => a.old_head r (exc he) hi)
    (fun _ he ne _ hi => a.extra_head r he ne hi)
  have low (i : I) (hi : i ∈ X) :
      ∀ y ∈ (insert g Y).erase u, Below v C z i (((insert g Y).erase u).erase y) :=
    fun _ _ => (a.universal_heads h hi u (exc hu)).down
      (value_mono_of_nonnegative v a.nn _ (erase_subset _ _))
  have old := fun i (hi : i ∉ X) => a.old_head r (exc hu) hi
  obtain ⟨t, berth⟩ := a.berth support
  apply a.back venue floor riseD h.1 (exc hu) keep cur buys old (t := t) _
    (fun _ hi _ hd => a.back_L r hu hi hd)
  apply berth.map
  intro i hi Q pay
  exact ⟨pay.1, (floor_bill (pay.at a.cost) (a.corner h.1 (exc hu) cur keep old low hi (h.2 i hi))).1.2,
    (floor_bill (pay.at a.cost) (low i hi)).1.2⟩

theorem Docket.confined (a : Docket v C f W s P N U r E B Z e p q t d x y b l m α X w R z k) :
    Confined v C U (outerS v C U X) (X.biUnion (headS v C U)) X := by
  rcases a.fork.split_support with ⟨g, h⟩ | h
  · exact (a.fork.no_universal (a.venue a.menu) a.pool_witness a.retained a.riseD h).elim
  exact h

#print axioms Fork.no_universal
#print axioms Docket.confined
end EFXNPlusFive.FreeHole
