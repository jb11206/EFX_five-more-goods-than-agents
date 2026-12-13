import EFXNPlusFive.Perturbation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A paid inventory on specific physical labels survives strictification.
The weights of outside singles exceed an inside singleton, and any pair
has strictly greater bonus than an inside singleton. -/
namespace EFXNPlusFive
open Finset
open scoped BigOperators

theorem exists_positive_generic_preserving_paid {I G : Type*}
    [Fintype I] [Fintype G] [DecidableEq G]
    (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (C : Finset G) (B : I → Finset G)
    (hshape : ∀ i, (∃ q, q ∉ C ∧ B i = {q}) ∨ 2 ≤ (B i).card)
    (hpaid : ∀ i g, g ∈ C → v i g ≤ value v i (B i)) :
    ∃ w : I → G → ℝ, (∀ i g, 0 < w i g) ∧
      (∀ i, Function.Injective (value w i)) ∧
      (∀ i S T, value v i S < value v i T → value w i S < value w i T) ∧
      ∀ i g, g ∈ C → w i g < value w i (B i) := by
  classical
  let comparisons : Finset (I × Finset G × Finset G) :=
    Finset.univ.filter (fun q => value v q.1 q.2.1 < value v q.1 q.2.2)
  let gap : I × Finset G × Finset G → ℝ :=
    fun q => value v q.1 q.2.2 - value v q.1 q.2.1
  have hgappos : ∀ q ∈ comparisons, 0 < gap q := by
    intro q hq
    exact sub_pos.mpr (Finset.mem_filter.mp hq).2
  obtain ⟨δ, hδ, hgap⟩ := exists_positive_lower_bound comparisons gap hgappos
  let weight : G → ℝ := fun g => if g ∈ C then 1 else 2
  have hw_one (g : G) : 1 ≤ weight g := by
    by_cases hg : g ∈ C <;> simp [weight, hg]
  have hw_pos (g : G) : 0 < weight g :=
    lt_of_lt_of_le zero_lt_one (hw_one g)
  let total : ℝ := ∑ g, weight g
  have htotal : 0 ≤ total := Finset.sum_nonneg (fun g _ => (hw_pos g).le)
  have hden : 0 < 2 * (total + 1) := by linarith
  let ε : ℝ := δ / (2 * (total + 1))
  have hε : 0 < ε := div_pos hδ hden
  have hεmul : ε * (2 * (total + 1)) = δ :=
    div_mul_cancel₀ δ (ne_of_gt hden)
  have hsmall : ε * total < δ := by nlinarith
  let u : I → G → ℝ := fun i g => v i g + ε * weight g
  have hu_nonneg : ∀ i g, 0 ≤ u i g :=
    fun i g => add_nonneg (hv i g) (mul_nonneg hε.le (hw_pos g).le)
  have hvalue (i : I) (S : Finset G) :
      value u i S = value v i S + ε * ∑ g ∈ S, weight g := by
    simp [u, value, Finset.sum_add_distrib, Finset.mul_sum]
  have hpreserve (i : I) (S T : Finset G) (h : value v i S < value v i T) :
      value u i S < value u i T := by
    have hmem : (i, S, T) ∈ comparisons := by simp [comparisons, h]
    have hgap' : δ ≤ value v i T - value v i S := hgap (i, S, T) hmem
    have hleft : (∑ g ∈ S, weight g) ≤ total :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun g _ _ => (hw_pos g).le)
    have hleft' : ε * (∑ g ∈ S, weight g) < δ :=
      (mul_le_mul_of_nonneg_left hleft hε.le).trans_lt hsmall
    have hright : 0 ≤ ε * (∑ g ∈ T, weight g) :=
      mul_nonneg hε.le (Finset.sum_nonneg (fun g _ => (hw_pos g).le))
    rw [hvalue, hvalue]
    linarith
  have htwo (i : I) : (2 : ℝ) ≤ ∑ g ∈ B i, weight g := by
    rcases hshape i with ⟨q, hq, hB⟩ | hB
    · simp [hB, weight, hq]
    · have hc : (2 : ℝ) ≤ ((B i).card : ℝ) := by exact_mod_cast hB
      have hs : (∑ _g ∈ B i, (1 : ℝ)) ≤ ∑ g ∈ B i, weight g :=
        Finset.sum_le_sum (fun g _ => hw_one g)
      exact hc.trans (by simpa using hs)
  have hupaid (i : I) (g : G) (hg : g ∈ C) :
      value u i {g} < value u i (B i) := by
    rw [hvalue, hvalue]
    have hnew : ε * 1 < ε * (∑ g ∈ B i, weight g) :=
      mul_lt_mul_of_pos_left ((by norm_num : (1 : ℝ) < 2).trans_le (htwo i)) hε
    have hold : value v i {g} ≤ value v i (B i) := by
      simpa [value] using hpaid i g hg
    simpa [weight, hg] using add_lt_add_of_le_of_lt hold hnew
  obtain ⟨w, hw, hgen, hkeep⟩ := exists_positive_generic_preserving u hu_nonneg
  refine ⟨w, hw, hgen, (fun i S T h => hkeep i S T (hpreserve i S T h)), ?_⟩
  intro i g hg
  simpa [value] using hkeep i {g} (B i) (hupaid i g hg)

#print axioms exists_positive_generic_preserving_paid
end EFXNPlusFive
