import EFXNPlusFive.CommonOutside

/-!
# A physical pad transfer after a mixed remount

The pad leaves one actual slot and enters another. Whether the recipient
holds a mixed pair or an exterior singleton, the same deck and price
check applies. Neither the old holder nor the new one is identified with
a price class.
-/
namespace EFXNPlusFive.CommonOutside
open Finset CommonTopMenu CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear Route)
variable {I G : Type*} [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {B Q : I → Finset G}
  {rank : I → ℕ} {h u g c e x y z : G} {p t m i j r : I} {σ : Equiv.Perm I}

def Realised (Q : I → Finset G) : Prop :=
  (∀ x, ∃ i, x ∈ Q i) ∧ ∀ i j x, x ∈ Q i → x ∈ Q j → i = j

omit [DecidableEq I] [DecidableEq G] in
theorem Realised.perm (s : Realised Q) (τ : Equiv.Perm I) : Realised (fun i => Q (τ i)) := by
  constructor
  · intro x
    obtain ⟨i,hi⟩ := s.1 x
    exact ⟨τ.symm i,by simpa using hi⟩
  exact fun i j x hi hj => τ.injective (s.2 _ _ x hi hj)

def dealt (Q : I → Finset G) (r m : I) (z h y : G) :=
  swapIn (swapIn Q m {h,y}) r (insert z (Q r))

@[simp] theorem dealt_r (Q : I → Finset G) (r m : I) (z h y : G) :
    dealt Q r m z h y r = insert z (Q r) := swapIn_self _ _ _

theorem dealt_m (rm : r ≠ m) : dealt Q r m z h y m = {h,y} := by
  simp [dealt,swapIn,rm.symm]

theorem dealt_off (ir : i ≠ r) (im : i ≠ m) : dealt Q r m z h y i = Q i := by
  rw [dealt,swapIn_off _ ir,swapIn_off _ im]

/-- Move precisely z from m to r in a full physical assignment. -/
theorem Realised.pad (s : Realised (swapIn Q m {z,h,y})) (rm : r ≠ m)
    (fresh : z ∉ ({h,y} : Finset G)) : Realised (dealt Q r m z h y) := by
  let A := swapIn Q m {z,h,y}
  let D := dealt Q r m z h y
  have other (i : I) (x : G) (xz : x ≠ z) : x ∈ D i ↔ x ∈ A i := by
    by_cases ir : i = r
    · rw [ir,show D r = insert z (Q r) from dealt_r _ _ _ _ _ _,
        show A r = Q r from swapIn_off _ rm]
      simp [xz]
    by_cases im : i = m
    · rw [im,show D m = {h,y} from dealt_m rm,
        show A m = {z,h,y} from swapIn_self _ _ _]
      simp [xz]
    rw [show D i = Q i from dealt_off ir im,show A i = Q i from swapIn_off _ im]
  have whereZ (i : I) (hi : z ∈ D i) : i = r := by
    by_contra ir
    by_cases im : i = m
    · rw [im,show D m = {h,y} from dealt_m rm] at hi
      exact fresh hi
    have h₁ : z ∈ A i := by
      rw [show A i = Q i from swapIn_off _ im]
      rwa [show D i = Q i from dealt_off ir im] at hi
    have h₂ : z ∈ A m := by simp [A]
    exact im (s.2 _ _ z h₁ h₂)
  constructor
  · intro x
    by_cases xz : x = z
    · exact ⟨r,by rw [xz,dealt_r]; simp⟩
    obtain ⟨i,hi⟩ := s.1 x
    exact ⟨i,(other i x xz).mpr hi⟩
  intro i j x hi hj
  by_cases xz : x = z
  · subst x
    exact (whereZ i hi).trans (whereZ j hj).symm
  exact s.2 i j x ((other i x xz).mp hi) ((other j x xz).mp hj)

def BuysPad (v : I → G → ℝ) (h : G) (T U : Finset G) (i : I) (w : ℝ) : Prop :=
  v i h ≤ w ∧ Heads v i T w ∧ Heads v i U w

omit [DecidableEq I] in
theorem BuysPad.mono {T U : Finset G} {w w' : ℝ} (a : BuysPad v h T U i w) (g : w ≤ w') :
    BuysPad v h T U i w' :=
  ⟨a.1.trans g,fun z hz => (a.2.1 z hz).trans g,fun z hz => (a.2.2 z hz).trans g⟩

abbrev hold (B : I → Finset G) (p : I) (c u : G) (σ : Equiv.Perm I) :=
  seated B p {c,u} σ

abbrev award (B : I → Finset G) (p r m : I) (c u z h y : G) (σ : Equiv.Perm I) :=
  dealt (hold B p c u σ) r m z h y

variable [Fintype I] [Fintype G]
namespace Remount
variable (s : Remount v C rank B p t m h u g c e σ)
include s

theorem actual (hr : Side v B t m r) (orient : (z = e ∧ y = g) ∨ (z = g ∧ y = e)) :
    Realised (award B p r m c u z h y σ) := by
  have nz : z ∉ ({h,y} : Finset G) := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [ (s.off_top s.other).symm,s.off_g s.other]
    simp [s.hg.symm,(s.off_g s.other).symm]
  apply Realised.pad _ hr.not_m nz
  let A := board B p t m {c,u} (B t) {z,h,y}
  have real : Realised A := board_real s.paid (s.parts orient)
  have eq : swapIn (hold B p c u σ) m {z,h,y} = fun i => A (σ i) := by
    funext i
    by_cases im : i = m
    · obtain ⟨_,pm,tm⟩ := CommonTopMenu.distinct s.paid
      simp [im,A,board,s.fix_m,pm.symm,tm.symm]
    have off : σ i ≠ m := fun h' => im (σ.injective (h'.trans s.fix_m.symm))
    rw [swapIn_off _ im]
    by_cases it : σ i = t
    · simp [A,hold,seated,swapIn,board,it]
    simp [A,hold,seated,swapIn,board,it,off]
  rw [eq]
  exact real.perm σ

/-- Only the true T and padded slot have non-atomic deletion costs.
The exposed original singleton, when present, is part of the latter. -/
theorem finish_pad (hr : Side v B t m r) (orient : (z = e ∧ y = g) ∨ (z = g ∧ y = e))
    (τ : Equiv.Perm I)
    (pay : ∀ i, BuysPad v h (B t) (insert z (hold B p c u σ r)) i
      (value v i (award B p r m c u z h y σ (τ i)))) : False := by
  have full := (s.actual hr orient).perm τ
  apply s.trial.no
  apply exists_efx_of_bundles v _ full.1 full.2
  intro i j
  have paid := pay i
  have cap (a : G) (ha : a ∈ C) := (s.highest.best i a ha).trans paid.1
  change Heads v i (dealt (hold B p c u σ) r m z h y (τ j)) _
  by_cases jr : τ j = r
  · rw [jr,dealt_r]
    exact paid.2.2
  by_cases jm : τ j = m
  · rw [jm,dealt_m hr.not_m]
    have yc : y ∈ C := orient.elim
      (fun a => a.2.symm ▸ s.spare.mem) (fun a => a.2.symm ▸ s.active s.other)
    exact pair_heads s.trial.nn paid.1 (cap _ yc)
  rw [dealt_off jr jm]
  by_cases jp : σ (τ j) = p
  · rw [hold,seated_at jp]
    exact pair_heads s.trial.nn (cap _ (s.active s.carried)) (cap _ s.live_u)
  rw [hold,seated_off jp]
  by_cases jt : σ (τ j) = t
  · rw [jt]; exact paid.2.1
  have off : σ (τ j) ≠ m := fun h' => jm (σ.injective (h'.trans s.fix_m.symm))
  obtain ⟨a,_,eq⟩ := s.paid.bare (σ (τ j)) (by simp [jp,jt,off])
  rw [eq]
  exact bare_heads ((s.trial.nn i h).trans paid.1)

end Remount

#print axioms Remount.finish_pad
end EFXNPlusFive.CommonOutside
