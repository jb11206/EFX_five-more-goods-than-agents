import EFXNPlusFive.CommonDepositPurse
import EFXNPlusFive.CommonAltStage

/-! [1231] §3. Keep the actual alternate ticket, reserving the two named rows; give t only the common high atom. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

variable {ρ : Equiv.Perm I} {l : I} {f n : G} {M K T : Finset G}

namespace Deposit
variable (D : Deposit v C rank O p t m h u g a b k z w A σ)
include D

theorem high_rack :
    ∃ V, Rack v (fun l => v l h) (Alt O t g z) p m {w,a,b,z,u} V ∧
      V t = {h} ∧ ∀ l, l ≠ t → V l = A l := by
  have three : 2 ≤ (Alt O t g z).card := by rw [D.alt_three D.zt];decide
  have stage := D.toTwoLow.desk_stage D.inside D.pose (D.toTwoLow.alt_parts D.zt) three D.bare
  let floor := fun l => if l = t then v l h else value v l (A l)
  have route : Travel v floor A p m t t (Equiv.refl I) :=
    ⟨rfl,rfl,rfl,fun l _ lt => by simp [floor,lt]⟩
  have paid (l : I) (_ : Other p m l) :
      Pays v (fun l => v l h) (Alt O t g z) l (floor l) := by
    by_cases lt : l = t
    · subst l
      simp only [floor,ite_true]
      exact ⟨le_rfl,heads_of_ge D.trial.nn (D.low D.zt D.pose .refl).1.le⟩
    simp only [floor,ite_eq_right lt]
    exact ⟨(D.setup.cap l).trans (D.pose.rise l),heads_of_ge D.trial.nn (D.paid_alt l)⟩
  have part (l : G) : l ∈ insert w (insert z (O p) ∪ O m) ↔
      l ∈ ({w,a,b,z,u} : Finset G) ∨ l ∈ ({h} : Finset G) := by
    rw [D.pp,D.topPair]
    simp only [mem_insert,mem_union,mem_singleton]
    tauto
  have sep (l : G) (lh : l ∈ ({h} : Finset G)) : l ∉ ({w,a,b,z,u} : Finset G) := by
    rw [mem_singleton.mp lh]
    have hw : h ≠ w := fun eq => D.wc (eq ▸ D.highest.label)
    have ha : h ≠ a := fun eq =>
      (distinct D.paid).2.1 (D.paid.unique p m _ D.cp (eq ▸ D.toTwoLow.at_m))
    simp [hw,ha,D.he,D.hz_ne D.zt,D.toTwoLow.hu]
  have witness := stage.install route paid {h} {w,a,b,z,u} part sep
    (.inr (.inl ⟨h,rfl⟩)) (by simp [floor,value])
  exact ⟨_,witness.rack,witness.endpoint,fun l lt => by simp [switched,lt]⟩

end Deposit
#print axioms Deposit.high_rack
end
end EFXNPlusFive.CommonTopMenu
