import EFXNPlusFive.CommonFundLift

/-! Transport the whole *current* funded suffix, beginning at the
other active holder, across two independently mounted tickets. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
variable {w' : G} {l : I}

namespace Deposit
variable (N : Deposit v C rank O p t m h u g c e k z w A σ)
include N


theorem original_path (slot : σ i = p) (path : Walk (XArrow v O A p t) i j) :
    Walk (RetainEdge v O A) i j := by
  induction path with
  | refl => exact .refl
  | @tail d l prev last ih =>
    have strict : value v d (A d) < value v d (A l) := last.2.2
    have lp : σ l ≠ p := by
      intro eq
      rw [N.pose.left eq] at strict
      exact (N.paid_alt d).not_gt strict
    have receipt : A l = O (σ l) :=
      (congrFun N.pose.seated_eq _).trans (seated_off lp)
    have stable : σ l = l := by
      by_contra moved
      have next := N.chain_end slot (show σ (σ l) ≠ σ l from fun eq => moved (σ.injective eq))
      have end' := next.trans (walk_back ih)
      rw [receipt] at strict
      exact no_loop N.trial.clear end' ((N.pose.rise d).trans_lt strict)
    rw [N.stationary stable] at strict
    exact ih.tail ⟨(N.pose.rise d).trans_lt strict,strict.le⟩

theorem suffix_price (M : Deposit v C rank O p t m h u g c e k x w' B τ)
    (miss : ¬ Fund v C rank O p t m h u g c e k x z) (atM : τ j = p)
    (path : Walk (XArrow v O B p t) j l) :
    value v l (A l) ≤ value v l (B l) := by
  by_cases lj : l = j
  · rw [lj];exact (N.poor M miss atM).le
  rw [N.stationary (N.below M miss atM (M.original_path atM path) lj)]
  exact M.pose.rise _

theorem suffix_walk (M : Deposit v C rank O p t m h u g c e k x w' B τ)
    (miss : ¬ Fund v C rank O p t m h u g c e k x z) (atM : τ j = p)
    (path : Walk (XArrow v O B p t) j l) :
    Walk (XArrow v O A p t) j l := by
  induction path with
  | refl => exact .refl
  | @tail d b prev last ih =>
    have bj : b ≠ j := by
      intro eq
      have end' : B b = Alt O t g x := by rw [eq,M.pose.left atM]
      have strict : value v d (B d) < value v d (B b) := last.2.2
      rw [end'] at strict
      exact (M.paid_alt _).not_gt strict
    have old := M.original_path atM (prev.tail last)
    have untouched : A b = B b :=
      (N.stationary (N.below M miss atM old bj)).trans (M.fixed_after atM (walk_back old) bj).symm
    refine ih.tail ⟨last.1,last.2.1,?_⟩
    unfold Arrow
    rw [untouched]
    exact (N.suffix_price M miss atM prev).trans_lt last.2.2

theorem isolated (M : Deposit v C rank O p t m h u g c e k x w' B τ)
    (miss : ¬ Fund v C rank O p t m h u g c e k z x)
    (other : ¬ Fund v C rank O p t m h u g c e k x z)
    (slot : σ i = p) (atM : τ j = p) :
    ¬ Walk (XArrow v O A p t) i j := by
  intro path
  apply miss
  apply N.fund slot M.zt (N.original_path slot path) (M.ends atM)
  by_cases ji : j = i
  · subst j
    rw [← M.pose.left atM];exact (N.poor M other atM).le
  rw [N.fixed_after slot (walk_back (N.original_path slot path)) ji]
  exact (M.ends atM).le

end Deposit
#print axioms Deposit.suffix_walk
#print axioms Deposit.isolated
end
end EFXNPlusFive.CommonTopMenu
