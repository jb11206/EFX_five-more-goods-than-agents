import EFXNPlusFive.CommonJoint

/-!
# A private first bare receipt

A strict predecessor of an ancestor is itself an ancestor. Thus, after
removing the unique active origin, the restricted acyclic graph has a
bare source whose only possible strict predecessor was that origin.
-/
namespace EFXNPlusFive.CommonJoint
open Finset
open EFXNPlusFive.Quartet (Walk Clear)
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {A : Finset I} {B : I → Finset G}
  {rank : I → ℕ} {d j : I}

theorem Trial.private_first (s : Trial v C rank A B) (dj : d ≠ j)
    (only : ∀ a ∈ A, Walk (Arc v B) a j → a = d) :
    ∃ r x, r ∉ A ∧ x ∉ C ∧ B r = {x} ∧ Arc v B d r ∧ Walk (Arc v B) r j ∧
      ∀ i, i ≠ d → value v i (B r) ≤ value v i (B i) := by
  classical
  let S := univ.filter (fun i => i ≠ d ∧ Walk (Arc v B) i j)
  have mem (i : I) : i ∈ S ↔ i ≠ d ∧ Walk (Arc v B) i j := by simp [S]
  obtain ⟨r,hr,source⟩ := s.clear S ⟨j,(mem j).mpr ⟨dj.symm,.refl⟩⟩
  obtain ⟨rd,path⟩ := (mem r).mp hr
  have bare : r ∉ A := fun ha => rd (only r ha path)
  obtain ⟨x,hx,eq⟩ := s.paid.bare r bare
  have privateRow (i : I) (hd : i ≠ d) : value v i (B r) ≤ value v i (B i) := by
    apply le_of_not_gt
    intro edge
    exact source i ((mem i).mpr ⟨hd,.head edge path⟩) edge
  refine ⟨r,x,bare,hx,eq,?_,path,privateRow⟩
  by_contra no
  apply bare
  apply s.source_active
  exact fun i => if hi : i = d then hi.symm ▸ le_of_not_gt no else privateRow i hi

#print axioms Trial.private_first
end EFXNPlusFive.CommonJoint
