import EFXNPlusFive

/-!
Independent client for the literal nonnegative excess-five theorem.
Only the root library is imported. In the exported end-user statement
there are no project predicates, restricted prices, or allocation inputs.
Arbitrary labels, all goods, and all owned deletions are quantified.
-/
namespace LiteralAudit
open scoped Classical
open Finset

/-- Both directions checked, including ownership of the removed good. -/
theorem exact_test {I G : Type*} [Fintype G] [DecidableEq G]
    (v : I → G → ℝ) (owner : G → I) :
    EFXNPlusFive.IsEFX v owner ↔
    ∀ i j g, owner g = j →
      (∑ x : G, if owner x = j ∧ x ≠ g then v i x else 0) ≤
       ∑ x : G, if owner x = i then v i x else 0 := by
  classical
  have others (j : I) (g : G) : (EFXNPlusFive.bundle owner j).erase g =
      univ.filter (fun x => owner x = j ∧ x ≠ g) := by
    ext x
    simp [and_comm]
  have mine (i : I) : EFXNPlusFive.bundle owner i = univ.filter (fun x => owner x = i) := by
    ext x
    simp
  constructor
  · intro paid i j g hg
    have ok := paid i j g ((EFXNPlusFive.mem_bundle owner j g).mpr hg)
    unfold EFXNPlusFive.value at ok
    rw [others,mine,sum_filter,sum_filter] at ok
    exact ok
  intro paid i j g hg
  unfold EFXNPlusFive.value
  rw [others,mine,sum_filter,sum_filter]
  exact paid i j g ((EFXNPlusFive.mem_bundle owner j g).mp hg)

theorem allocated {I G : Type*} [Fintype I] [Fintype G]
    (agents : 0 < Fintype.card I) (count : Fintype.card G = Fintype.card I + 5)
    (v : I → G → ℝ) (nonneg : ∀ i g, 0 ≤ v i g) :
    ∃ owner : G → I, ∀ i j g, owner g = j →
      (∑ x : G, if owner x = j ∧ x ≠ g then v i x else 0) ≤
       ∑ x : G, if owner x = i then v i x else 0 := by
  classical
  obtain ⟨owner,ok⟩ := EFXNPlusFive.excess_five (Fintype.card_pos_iff.mp agents) count v nonneg
  exact ⟨owner,(exact_test v owner).mp ok⟩

#check @EFXNPlusFive.excess_five
#check @LiteralAudit.allocated
#print axioms EFXNPlusFive.excess_five
#print axioms LiteralAudit.exact_test
#print axioms LiteralAudit.allocated
end LiteralAudit

