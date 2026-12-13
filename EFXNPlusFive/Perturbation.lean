import EFXNPlusFive.Core
import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite positive generic reduction. The strict-preserving binary-bonus
construction is adapted from the earlier EFXExcessFour.Perturbation, commit
5c086748c91d6750a2ac6728c95c2ba940552c67; here the deletion endpoint is
the exact complete, labelled owner-map formulation. -/
namespace EFXNPlusFive
open Finset
open scoped BigOperators

/-- A finite family of positive reals has a common positive lower bound.
The empty family is allowed. -/
theorem exists_positive_lower_bound {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, δ ≤ f a := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨1, by norm_num, by simp⟩
  | @insert a s _ha ih =>
      intro hf
      obtain ⟨δ, hδ, hbound⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      refine ⟨min δ (f a), lt_min hδ (hf a (Finset.mem_insert_self a s)), ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound b hb)

/-- Positive binary bonuses give different sums to different finite bundles. -/
theorem exists_positive_injective_subset_sum {Good : Type*} [Fintype Good] :
    ∃ b : Good → ℝ, (∀ g, 0 < b g) ∧
      Function.Injective (fun S : Finset Good => ∑ g ∈ S, b g) := by
  classical
  let r : Good → ℕ := fun g => (Fintype.equivFin Good g).val
  have hr : Function.Injective r :=
    Fin.val_injective.comp (Fintype.equivFin Good).injective
  let b : Good → ℝ := fun g => ((2 : ℕ) ^ r g : ℝ)
  refine ⟨b, ?_, ?_⟩
  · intro g
    dsimp [b]
    exact_mod_cast (pow_pos (by norm_num : 0 < (2 : ℕ)) (r g))
  · intro S T hST
    have hnat : (∑ g ∈ S, (2 : ℕ) ^ r g) = ∑ g ∈ T, (2 : ℕ) ^ r g := by
      change (∑ g ∈ S, (((2 : ℕ) ^ r g) : ℝ)) =
        ∑ g ∈ T, (((2 : ℕ) ^ r g) : ℝ) at hST
      exact_mod_cast hST
    have hsum (U : Finset Good) :
        (∑ k ∈ U.image r, (2 : ℕ) ^ k) = ∑ g ∈ U, (2 : ℕ) ^ r g := by
      exact Finset.sum_image (fun _ _ _ _ h => hr h)
    apply Finset.image_injective hr
    apply Finset.geomSum_injective (by norm_num : 2 ≤ (2 : ℕ))
    exact (hsum S).trans (hnat.trans (hsum T).symm)

/-- Every finite nonnegative profile has a positive generic perturbation that
preserves every original strict comparison of subset values. -/
theorem exists_positive_generic_preserving {Agent Good : Type*}
    [Fintype Agent] [Fintype Good]
    (v : Agent → Good → ℝ) (hv : (∀ i g, 0 ≤ v i g)) :
    ∃ w : Agent → Good → ℝ, (∀ i g, 0 < w i g) ∧ (∀ i, Function.Injective (value w i)) ∧
      ∀ i S T, value v i S < value v i T → value w i S < value w i T := by
  classical
  let comparisons : Finset (Agent × Finset Good × Finset Good) :=
    Finset.univ.filter (fun q => value v q.1 q.2.1 < value v q.1 q.2.2)
  let gap : Agent × Finset Good × Finset Good → ℝ :=
    fun q => value v q.1 q.2.2 - value v q.1 q.2.1
  have hgap_pos : ∀ q ∈ comparisons, 0 < gap q := by
    intro q hq
    exact sub_pos.mpr (Finset.mem_filter.mp hq).2
  obtain ⟨δ, hδ, hgap⟩ := exists_positive_lower_bound comparisons gap hgap_pos
  obtain ⟨b, hb, hbinj⟩ := exists_positive_injective_subset_sum (Good := Good)
  let B : ℝ := ∑ g, b g
  have hB : 0 ≤ B := Finset.sum_nonneg (fun g _ => (hb g).le)
  have hden : 0 < 2 * (B + 1) := by linarith
  let ε : ℝ := δ / (2 * (B + 1))
  have hε : 0 < ε := div_pos hδ hden
  have hεmul : ε * (2 * (B + 1)) = δ :=
    div_mul_cancel₀ δ (ne_of_gt hden)
  have hsmall : ε * B < δ := by nlinarith
  let w : Agent → Good → ℝ := fun i g => v i g + ε * b g
  have hwvalue (i : Agent) (S : Finset Good) :
      value w i S = value v i S + ε * ∑ g ∈ S, b g := by
    simp [value, w, Finset.sum_add_distrib, Finset.mul_sum]
  have hbonus_nonneg (S : Finset Good) : 0 ≤ ∑ g ∈ S, b g :=
    Finset.sum_nonneg (fun g _ => (hb g).le)
  have hbonus_le (S : Finset Good) : (∑ g ∈ S, b g) ≤ B := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun g _ _ => (hb g).le)
  have hpreserve : ∀ i S T, value v i S < value v i T → value w i S < value w i T := by
    intro i S T hST
    have hmem : (i, S, T) ∈ comparisons := by
      simp [comparisons, hST]
    have hsep : δ ≤ value v i T - value v i S := hgap (i, S, T) hmem
    have hleft : ε * (∑ g ∈ S, b g) < δ :=
      (mul_le_mul_of_nonneg_left (hbonus_le S) hε.le).trans_lt hsmall
    have hright : 0 ≤ ε * (∑ g ∈ T, b g) := mul_nonneg hε.le (hbonus_nonneg T)
    rw [hwvalue, hwvalue]
    linarith
  refine ⟨w, ?_, ?_, hpreserve⟩
  · intro i g
    exact add_pos_of_nonneg_of_pos (hv i g) (mul_pos hε (hb g))
  · intro i S T hST
    by_cases hold : value v i S = value v i T
    · apply hbinj
      apply mul_left_cancel₀ (ne_of_gt hε)
      rw [hwvalue, hwvalue] at hST
      linarith
    · rcases lt_or_gt_of_ne hold with hlt | hgt
      · exact False.elim ((ne_of_lt (hpreserve i S T hlt)) hST)
      · exact False.elim ((ne_of_gt (hpreserve i T S hgt)) hST)

theorem isEFX_transfer_of_strict_preservation {I G : Type*}
    [Fintype G] [DecidableEq G] (v w : I → G → ℝ) (a : OwnerMap I G)
    (h : ∀ i S T, value v i S < value v i T → value w i S < value w i T)
    (ha : IsEFX w a) : IsEFX v a := by
  intro i j g hg
  by_contra! hv
  exact (not_lt_of_ge (ha i j g hg)) (h i (bundle a i) ((bundle a j).erase g) hv)

theorem exactStatement_of_positive_generic (I G : Type*)
    [Fintype I] [Fintype G] [DecidableEq G]
    (hgeneric : Nonempty I → Fintype.card G = Fintype.card I + 5 →
      ∀ w : I → G → ℝ, (∀ i g, 0 < w i g) →
      (∀ i, Function.Injective (value w i)) → ∃ a : OwnerMap I G, IsEFX w a) :
    ExactStatement I G := by
  intro hi hcard v hv
  obtain ⟨w, hw, hgen, hkeep⟩ := exists_positive_generic_preserving v hv
  obtain ⟨a, ha⟩ := hgeneric hi hcard w hw hgen
  exact ⟨a, isEFX_transfer_of_strict_preservation v w a hkeep ha⟩

#print axioms exactStatement_of_positive_generic
end EFXNPlusFive
