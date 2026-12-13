import EFXNPlusFive.CommonInnerContestClose

/-! The restricted G sweep starts at a genuinely disputed G head.
Use the old p-last one-slot selector to obtain a private sponsor.
Numerical low bounds obtained with a different sponsor do not need
to be transported to this physical placement. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C : Finset G} {p t m i : I}
  {rank : I → ℕ} {h u g x z : G}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem g_sponsor (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (hm : Home v O t m) :
    ∃ z σ A, z ∉ C ∧ Pose v O p t m {x,g} (O m) A σ ∧ A p = {z} ∧
      (∀ k, k ≠ p → v k z ≤ value v k (O k)) := by
  obtain ⟨path,out,_,_⟩ := s.pair_location hx bid
  have legal : ({x,g} : Finset G) = {x,g} := rfl
  obtain ⟨ρ,mount⟩ := mount_of_path (X:=fun k => ¬ Home v O t k)
    (D:=fun q => q = {x,g}) s.trial.clear legal path (fun k prev hi => out (hi.trans prev)) bid
  obtain ⟨P,σ,chosen⟩ := choose_mount ⟨_,ρ,mount⟩
  have same : P = {x,g} := chosen.ok
  subst P
  have pose := chosen_to_pose s chosen
  have pout : ¬ Home v O t p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
  have σp : σ p ≠ p := by
    intro stays
    have take := chosen.buyer stays
    exact (not_lt_of_ge (s.no_p_g hx)) take
  have σm : σ p ≠ m := fun eq => pose.frozen.out pout (eq.symm ▸ hm)
  obtain ⟨z,zc,receipt⟩ := pose.aside_mem s.paid pout σp σm
  have old : O (σ p) = {z} := (pose.aside σp σm).symm.trans receipt
  refine ⟨z,σ,_,zc,pose,receipt,?_⟩
  intro k kp
  have origin (i : I) (outside : ¬ Home v O t i) : Home v O p i := by
    rcases s.origins i with p|t|m
    · exact p
    · exact (outside t).elim
    exact (outside (hm.trans m)).elim
  have price := chosen.private_first s.trial.clear pout
    (fun i j jOut ij iIn => jOut (iIn.trans ij)) origin σp k kp
  simpa only [old,value,sum_singleton] using price

theorem g_restricted_max (U : Finset G) (xU : x ∈ U)
    (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g}) (hm : Home v O t m) :
    ∃ z P A σ, z ∉ C ∧ Pose v O p t m P (O m) A σ ∧ A p = {z} ∧
      (∃ y ∈ U, P = {y,g}) ∧ (∀ k, k ≠ p → v k z ≤ value v k (O k)) ∧
      ∀ Q B τ, Pose v O p t m Q (O m) B τ → B p = {z} →
        (∃ y ∈ U, Q = {y,g}) →
        ¬ (Rise v A B ∧ ∃ k, value v k (A k) < value v k (B k)) := by
  obtain ⟨z,σ,A,zc,pose,receipt,sponsor⟩ := s.g_sponsor hx bid hm
  let legal (P : Finset G) (A : I → Finset G) := A p = {z} ∧ ∃ y ∈ U, P = {y,g}
  have seedLegal : ∃ P A σ, Pose v O p t m P (O m) A σ ∧ legal P A :=
    ⟨{x,g},A,σ,pose,receipt,x,xU,rfl⟩
  obtain ⟨P,B,τ,picked,⟨same,choose⟩,opt⟩ := choose_inner legal seedLegal
  exact ⟨z,P,B,τ,zc,picked,same,choose,sponsor,fun Q W ρ po same get => opt Q W ρ po ⟨same,get⟩⟩

end TwoLow
#print axioms TwoLow.g_sponsor
#print axioms TwoLow.g_restricted_max
end EFXNPlusFive.CommonTopMenu
