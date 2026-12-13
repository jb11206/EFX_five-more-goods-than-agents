import EFXNPlusFive.CommonDeal

/-!
# The last triple may be split against any named bare slot

This is the physical completion interface for [1466]. One slot contains
a genuine C triple A, another triple D may be present, and every other
slot is a C pair or a singleton. A successful comparison pays the actual
heads of A, or exchanges one named atom for an exposed bare label.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear Route)
variable {I G : Type*} [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {Q B : I → Finset G} {C A D U : Finset G} {h x z : G} {r m i : I}

def Light (C D U : Finset G) : Prop :=
  U = D ∨ (U.card = 2 ∧ U ⊆ C) ∨ ∃ a, U = {a}

def Covers (v : I → G → ℝ) (h : G) (D : Finset G) (i : I) (w : ℝ) : Prop :=
  v i h ≤ w ∧ Heads v i D w

omit [DecidableEq I] in
theorem Covers.mono {a b : ℝ} (s : Covers v h D i a) (ab : a ≤ b) :
    Covers v h D i b := ⟨s.1.trans ab,fun y hy => (s.2 y hy).trans ab⟩

omit [DecidableEq I] in
theorem Covers.light {a : ℝ} (s : Covers v h D i a) (nn : ∀ i z, 0 ≤ v i z)
    (top : Highest v C h) (hu : Light C D U) : Heads v i U a := by
  rcases hu with eq|⟨two,sub⟩|⟨b,eq⟩
  · rw [eq]; exact s.2
  · obtain ⟨x,y,_,eq⟩ := card_eq_two.mp two
    rw [eq] at sub ⊢
    exact pair_heads nn ((top.best i x (sub (by simp))).trans s.1)
      ((top.best i y (sub (by simp))).trans s.1)
  rw [eq]; exact bare_heads ((nn _ h).trans s.1)

structure Tray (v : I → G → ℝ) (C A D : Finset G) (h : G) (Q : I → Finset G)
    (m : I) : Prop where
  nn : ∀ i z, 0 ≤ v i z
  top : Highest v C h
  full : Realised Q
  whole : Q m = A
  size : A.card = 3
  inside : A ⊆ C
  light : ∀ i, i ≠ m → Light C D (Q i)

def divided (Q : I → Finset G) (m r : I) (z : G) :=
  swapIn (swapIn Q m ((Q m).erase z)) r (insert z (Q r))

@[simp] theorem divided_r (Q : I → Finset G) (m r : I) (z : G) :
    divided Q m r z r = insert z (Q r) := swapIn_self _ _ _
theorem divided_m (rm : r ≠ m) : divided Q m r z m = (Q m).erase z := by
  simp [divided,swapIn,rm.symm]
theorem divided_off (ir : i ≠ r) (im : i ≠ m) : divided Q m r z i = Q i := by
  rw [divided,swapIn_off _ ir,swapIn_off _ im]

namespace Tray
variable (s : Tray v C A D h Q m)
include s

theorem split (rm : r ≠ m) (hz : z ∈ A) : Realised (divided Q m r z) := by
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp (show (A.erase z).card = 2 by
    rw [card_erase_of_mem hz,s.size])
  have core : Q m = {z,a,b} := by rw [← eq,insert_erase hz,s.whole]
  have unchanged : swapIn Q m {z,a,b} = Q := by
    funext j
    by_cases jm : j = m
    · rw [jm,swapIn_self,core]
    exact swapIn_off _ jm
  have orig : Realised (swapIn Q m {z,a,b}) := unchanged.symm ▸ s.full
  have nz : z ∉ ({a,b} : Finset G) := by rw [← eq]; exact notMem_erase _ _
  rw [divided,s.whole,eq]
  exact orig.pad rm nz

variable [Fintype G]

omit [DecidableEq I] in
theorem finish (τ : Equiv.Perm I)
    (bank : ∀ i, Covers v h D i (value v i (Q (τ i))) ∧
      Heads v i A (value v i (Q (τ i)))) : ∃ f : OwnerMap I G, IsEFX v f := by
  have phys := s.full.perm τ
  apply exists_efx_of_bundles v _ phys.1 phys.2
  intro i j
  change Heads v i (Q (τ j)) (value v i (Q (τ i)))
  by_cases jm : τ j = m
  · rw [jm,s.whole]; exact (bank i).2
  exact (bank i).1.light s.nn s.top (s.light _ jm)

theorem finish_split (rm : r ≠ m) (hz : z ∈ A) (slot : Q r = {x})
    (τ : Equiv.Perm I)
    (bank : ∀ i, Covers v h D i (value v i (divided Q m r z (τ i))) ∧
      v i x ≤ value v i (divided Q m r z (τ i))) :
    ∃ f : OwnerMap I G, IsEFX v f := by
  have phys := (s.split rm hz).perm τ
  apply exists_efx_of_bundles v _ phys.1 phys.2
  intro i j
  have ok := (bank i).1
  change Heads v i (divided Q m r z (τ j)) (value v i (divided Q m r z (τ i)))
  by_cases jr : τ j = r
  · rw [jr,divided_r,slot]
    exact pair_heads s.nn ((s.top.best i z (s.inside hz)).trans ok.1) (bank i).2
  by_cases jm : τ j = m
  · rw [jm,divided_m rm,s.whole]
    exact ok.light s.nn s.top (.inr (.inl ⟨by rw [card_erase_of_mem hz,s.size],
      (erase_subset z A).trans s.inside⟩))
  rw [divided_off jr jm]
  exact ok.light s.nn s.top (s.light _ jm)

end Tray
#print axioms Tray.finish_split
end EFXNPlusFive.CommonOutside
