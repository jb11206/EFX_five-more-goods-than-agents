import LiteralAudit

/-! Optional consequences; not imported by the exact theorem or its independent test. -/
namespace LiteralAudit
open scoped Classical
open Finset

/-- Add precisely enough zero-priced labels to attain equality, then
forget those labels. Each retained test deletes the same original good. -/
theorem at_most {I G : Type*} [Fintype I] [Fintype G]
    (agents : 0 < Fintype.card I) (count : Fintype.card G ≤ Fintype.card I + 5)
    (v : I → G → ℝ) (nonneg : ∀ i g, 0 ≤ v i g) :
    ∃ owner : G → I, ∀ i j g, owner g = j →
      (∑ x : G, if owner x = j ∧ x ≠ g then v i x else 0) ≤
       ∑ x : G, if owner x = i then v i x else 0 := by
  classical
  let n := Fintype.card I + 5 - Fintype.card G
  let w : I → G ⊕ Fin n → ℝ := fun i => Sum.elim (v i) (fun _ => 0)
  have size : Fintype.card (G ⊕ Fin n) = Fintype.card I + 5 := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_sub_of_le count
  have nn (i : I) (y : G ⊕ Fin n) : 0 ≤ w i y := by
    cases y with
    | inl g => exact nonneg i g
    | inr _ => exact le_rfl
  obtain ⟨a,valid⟩ := allocated agents size w nn
  refine ⟨fun x => a (.inl x),?_⟩
  intro i j g hg
  have h := valid i j (.inl g) hg
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at h
  simpa [w] using h

/-- A concrete regression: testing deletion of *only* positively valued
goods accepts this map. Its zero-priced deletion violates the actual test. -/
noncomputable def onePrice (_ : Fin 2) (x : Fin 7) : ℝ := if x = 0 then 1 else 0
def oneOwner (_ : Fin 7) : Fin 2 := 1

theorem deletion_regression :
    (∀ i j g, oneOwner g = j → 0 < onePrice i g →
      (∑ x : Fin 7, if oneOwner x = j ∧ x ≠ g then onePrice i x else 0) ≤
       ∑ x : Fin 7, if oneOwner x = i then onePrice i x else 0) ∧
    ¬ EFXNPlusFive.IsEFX onePrice oneOwner := by
  constructor
  · intro i j g hg pos
    have eq : g = 0 := by
      by_contra ne
      simp [onePrice,ne] at pos
    subst g
    have null : (∑ x : Fin 7, if oneOwner x = j ∧ x ≠ 0 then onePrice i x else 0) = 0 := by
      apply sum_eq_zero
      intro x _
      by_cases zero : x = 0 <;> simp [onePrice,zero]
    rw [null]
    apply sum_nonneg
    intro x _
    simp only [onePrice]
    split_ifs <;> simp
  intro ok
  have fail := (exact_test onePrice oneOwner).mp ok 0 1 1 rfl
  simp [oneOwner] at fail
  let f (x : Fin 7) := if oneOwner x = 1 ∧ x ≠ 1 then onePrice 0 x else 0
  have pos (x) (_ : x ∈ (univ : Finset (Fin 7))) : 0 ≤ f x := by
    simp only [f,onePrice]
    split_ifs <;> simp
  have bound := (single_le_sum pos (mem_univ 0)).trans (show ∑ x, f x ≤ 0 by simpa [f,oneOwner] using fail)
  simp [f,oneOwner,onePrice] at bound
  exact not_le_of_gt (zero_lt_one : (0 : ℝ) < 1) bound

#print axioms LiteralAudit.at_most
#print axioms LiteralAudit.deletion_regression
end LiteralAudit

