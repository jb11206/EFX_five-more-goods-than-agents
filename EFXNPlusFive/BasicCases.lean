import EFXNPlusFive.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Direct base cases and a physical-deletion sufficient criterion. -/
namespace EFXNPlusFive

variable {I G : Type*}

theorem value_mono_of_nonnegative (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (i : I) {S T : Finset G} (hst : S ⊆ T) : value v i S ≤ value v i T :=
  Finset.sum_le_sum_of_subset_of_nonneg hst (fun g _ _ => hv i g)

theorem value_nonnegative (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (i : I) (S : Finset G) : 0 ≤ value v i S :=
  Finset.sum_nonneg (fun g _ => hv i g)

theorem exists_efx_of_subsingleton [Nonempty I] [Subsingleton I] [Fintype G]
    [DecidableEq G] (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ a : OwnerMap I G, IsEFX v a := by
  let i₀ : I := Classical.choice ‹Nonempty I›
  refine ⟨fun _ => i₀, ?_⟩
  intro i j g _
  have hij : j = i := Subsingleton.elim _ _
  subst j
  exact value_mono_of_nonnegative v hv i (Finset.erase_subset _ _)

theorem literalEFX_of_guard [DecidableEq G] (v : I → G → ℝ) (B : I → Finset G)
    (F : I → ℝ) (hpaid : ∀ i, F i ≤ value v i (B i))
    (hguard : ∀ i j g, g ∈ B j → value v i ((B j).erase g) ≤ F i) :
    LiteralEFX v B :=
  fun i j g hg => (hguard i j g hg).trans (hpaid i)

/-- A funded pair placement is safe on its occupied goods, independently of
whether the free good can be placed. This criterion does not discard zero goods. -/
theorem literalEFX_of_paid_pairs [DecidableEq G] (v : I → G → ℝ)
    (B : I → Finset G) (C : Finset G) (F : I → ℝ)
    (hF : ∀ i, 0 ≤ F i) (hmax : ∀ i g, g ∈ C → v i g ≤ F i)
    (hpaid : ∀ i, F i ≤ value v i (B i))
    (hshape : ∀ j, (B j).card ≤ 1 ∨ ((B j).card ≤ 2 ∧ B j ⊆ C)) :
    LiteralEFX v B := by
  apply literalEFX_of_guard v B F hpaid
  intro i j g hg
  have herase : ((B j).erase g).card + 1 = (B j).card :=
    Finset.card_erase_add_one hg
  rcases hshape j with hsingle | ⟨hpair, hsub⟩
  · have hempty : (B j).erase g = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [hempty, value] using hF i
  · have hcard : ((B j).erase g).card ≤ 1 := by omega
    by_cases h0 : ((B j).erase g).card = 0
    · simpa [Finset.card_eq_zero.mp h0, value] using hF i
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : ((B j).erase g).card = 1)
      have hmem : a ∈ (B j).erase g := by simp [ha]
      have hac : a ∈ C := hsub (Finset.mem_of_mem_erase hmem)
      simpa [ha, value] using hmax i a hac

#print axioms exists_efx_of_subsingleton
#print axioms literalEFX_of_paid_pairs
end EFXNPlusFive
