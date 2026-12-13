import EFXNPlusFive.CommonTOnlyHole

/-! Original strict predecessors and the final missing seat on the
part of the original triple cone disjoint from both pair cones. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C : Finset G}
  {p t m d : I} {rank : I → ℕ} {h u g : G}

def TOnly (v : I → G → ℝ) (O : I → Finset G) (p t m i : I) : Prop :=
  Home v O t i ∧ ¬ Home v O p i ∧ ¬ Home v O m i

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem t_only_predecessor {i j : I} (jz : TOnly v O p t m j)
    (e : Arc v O i j) : TOnly v O p t m i := by
  have np : ¬ Home v O p i := fun w => jz.2.1 (.tail w e)
  have nm : ¬ Home v O m i := fun w => jz.2.2 (.tail w e)
  exact ⟨(s.origins i).resolve_left np |>.resolve_right nm,np,nm⟩

theorem t_only_not_bare {i : I} {z : G} (iz : TOnly v O p t m i)
    (zc : z ∉ C) (old : O i = {z})
    (src : ∀ j, TOnly v O p t m j → value v j (O i) ≤ value v j (O j)) : False := by
  have global : Source v O i := by
    intro j
    exact le_of_not_gt fun bid => (not_lt_of_ge (src j (s.t_only_predecessor iz bid))) bid
  exact zc ((s.paid.active i (s.trial.source_active global)).2 (by simp [old]))

theorem t_only_fill (dz : TOnly v O p t m d)
    (pay : ∀ i, i ≠ d → Can v h (O t) A d i i)
    (unique : ∀ i j, TOnly v O p t m i → TOnly v O p t m j →
      ∀ x, x ∈ A i → x ∈ A j → i = j)
    (core : ∀ i, TOnly v O p t m i → A i ⊆ C → i = d)
    (old : ∀ j, TOnly v O p t m j → ¬ A j ⊆ C →
      ∃ i z, TOnly v O p t m i ∧ z ∈ A j ∧ z ∉ C ∧ O i = {z})
    (reaches : ∃ i, TOnly v O p t m i ∧ Can v h (O t) A d i d) :
    ∃ τ : Equiv.Perm I, (∀ i, ¬ TOnly v O p t m i → τ i = i) ∧
      ∀ i, Can v h (O t) A d i (τ i) := by
  have hg := (s.paid.active m (by simp)).2 s.at_m
  have clear : Clear (OnSide (TOnly v O p t m) (Arc v O)) := by
    intro S ne
    obtain ⟨i,hi,bare⟩ := s.trial.clear S ne
    exact ⟨i,hi,fun j hj e => bare j hj e.2.2⟩
  have deck : OneHole v O A C (O t) h d (TOnly v O p t m) :=
    ⟨s.trial.nn,dz,pay,unique,core,old,fun i _ => s.paid.paid i h hg,
      fun i _ e he => s.paid.efx i t e he,clear,fun _ _ => s.t_only_not_bare,reaches⟩
  exact deck.fill
end TwoLow
#print axioms TwoLow.t_only_fill
end EFXNPlusFive.CommonTopMenu
