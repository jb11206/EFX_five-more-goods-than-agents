import EFXNPlusFive.CommonFundAppend

/-! The old directed graph is used only after the priced first edge.
The suffix is unchanged because every changed row is an ancestor of
the new ticket holder. This works also when the first edge ties the
current ticket, without any perturbation inside this argument. -/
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

theorem fixed_after (slot : σ i = p) (ij : Home v O i j) (ji : j ≠ i) :
    A j = O j := N.stationary (N.after slot ij ji)

theorem pay_after (slot : σ i = p) (ij : Home v O i j) (ji : j ≠ i)
    (jl : Home v O j l) : Walk (RetainEdge v O A) j l := by
  change Walk (Arrow v O) j l at jl
  induction jl with
  | refl => exact .refl
  | @tail d k' head last ih =>
    have di : d ≠ i := by
      intro eq
      exact ji (N.no_return (show Home v O j i by rw [← eq];exact head) ij)
    have old := N.fixed_after slot (ij.trans head) di
    exact ih.tail ⟨last,by rw [old];exact le_of_lt last⟩

theorem transport (slot : σ i = p) (M : Deposit v C rank O p t m h u g c e k z w' B τ)
    (ij : Home v O i j) : B j = A j := by
  have new := N.unique_end M slot
  by_cases ji : j = i
  · rw [ji,M.pose.left new,N.pose.left slot]
  rw [N.fixed_after slot ij ji,M.fixed_after new ij ji]

theorem fund (slot : σ i = p) (xt : x ∈ O t) (path : Walk (RetainEdge v O A) i j)
    (bid : value v j (O j) < value v j (Alt O t g x))
    (pay : value v j (A j) ≤ value v j (Alt O t g x)) :
    Fund v C rank O p t m h u g c e k z x := by
  intro q B τ M
  have now : Walk (RetainEdge v O B) i j := by
    clear bid pay
    induction path with
    | refl => exact .refl
    | @tail r s prev last ih =>
      exact ih.tail ⟨last.1,by rw [N.transport slot M (walk_back prev)];exact last.2⟩
  have payB : value v j (B j) ≤ value v j (Alt O t g x) := by
    rw [N.transport slot M (walk_back path)];exact pay
  obtain ⟨D,ρ,E,up⟩ := M.append (N.unique_end M slot) xt now bid payB
  exact ⟨q,D,ρ,E,up⟩

theorem fund_edge (slot : σ i = p) (xt : x ∈ O t)
    (first : value v i (A i) ≤ value v i (O j))
    (later : Home v O j l) (bid : value v l (O l) < value v l (Alt O t g x)) :
    Fund v C rank O p t m h u g c e k z x := by
  have strict : Arrow v O i j := by
    rw [N.pose.left slot] at first
    exact (N.ends slot).trans_le first
  have ji : j ≠ i := fun eq => no_loop N.trial.clear (eq ▸ (.refl : Home v O i i)) strict
  have li : l ≠ i := fun eq => no_loop N.trial.clear (show Home v O j i by rw [← eq];exact later) strict
  have tail' := N.pay_after slot (.single strict) ji later
  refine N.fund slot xt (.head ⟨strict,first⟩ tail') bid ?_
  rw [N.fixed_after slot (.head strict later) li]; exact bid.le

theorem poor (M : Deposit v C rank O p t m h u g c e k x w' B τ)
    (miss : ¬ Fund v C rank O p t m h u g c e k x z) (atM : τ j = p) :
    value v j (A j) < value v j (B j) := by
  by_contra! paid
  apply miss
  let i := σ.symm p
  have slot : σ i = p := σ.apply_symm_apply p
  by_cases ji : j = i
  · have slot' : σ j = p := ji ▸ slot
    rw [N.pose.left slot'] at paid
    exact M.fund atM N.zt .refl (N.ends slot') paid
  have up : value v j (O j) < value v j (A j) := by
    rw [M.pose.left atM] at paid
    exact (M.ends atM).trans_le paid
  obtain ⟨_,tail',eq⟩ := N.new_tail slot ji up
  rw [eq] at paid
  exact M.fund_edge atM N.zt paid tail' (N.ends slot)

theorem below (M : Deposit v C rank O p t m h u g c e k x w' B τ)
    (miss : ¬ Fund v C rank O p t m h u g c e k x z) (atM : τ j = p)
    (path : Walk (RetainEdge v O B) j l) (lj : l ≠ j) : σ l = l := by
  by_contra moved
  apply miss
  let i := σ.symm p
  have slot : σ i = p := σ.apply_symm_apply p
  have old := walk_back path
  have tail' := N.chain_end slot moved
  have path' := path.trans (M.pay_after atM old lj tail')
  have ij : i ≠ j := by
    intro eq
    exact lj (N.no_return (show Home v O l j by rw [← eq];exact tail') old)
  apply M.fund atM N.zt path' (N.ends slot)
  rw [M.fixed_after atM (old.trans tail') ij]
  exact (N.ends slot).le

end Deposit
#print axioms Deposit.poor
#print axioms Deposit.below
end
end EFXNPlusFive.CommonTopMenu
