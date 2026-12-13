import EFXNPlusFive.CommonFund

/-! Every changed row is on the old chain ending at the new active
holder. Since all original bidders have to be paid, this also makes
the endpoint of each ticket independent of the chosen assignment. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
variable {w' : G} {τ' : Equiv.Perm I}

namespace Deposit
variable (N : Deposit v C rank O p t m h u g c e k z w A σ)
include N


theorem mount : Mount v O p (fun i => ¬ Home v O t i) (fun _ => True)
    (Alt O t g z) σ :=
  N.pose.to_mount N.paid (fun i eq => N.toTwoLow.spare.free i
    (eq ▸ (show g ∈ Alt O t g z from mem_insert_self ..))) trivial

theorem out (slot : σ i = p) : InX v O p t i := by
  refine ⟨fun eq => N.active (eq ▸ slot),?_⟩
  exact fun ti => N.outside ((N.pose.frozen i ti).symm.trans slot ▸ ti)

theorem ends (slot : σ i = p) :
    value v i (O i) < value v i (Alt O t g z) := N.mount.buyer slot

theorem stationary (same : σ i = i) : A i = O i := by
  have ip : i ≠ p := fun eq => N.active (eq ▸ same)
  rw [N.pose.seated_eq]
  change seated O p (Alt O t g z) σ i = O i
  rw [seated_off (show σ i ≠ p by rwa [same]),same]

theorem chain_end (slot : σ i = p) (moved : σ j ≠ j) : Home v O j i := by
  classical
  by_contra no
  let Y := univ.filter (fun a => σ a ≠ a ∧ ¬ Home v O a i)
  have mem (a) : a ∈ Y ↔ σ a ≠ a ∧ ¬ Home v O a i := by simp [Y]
  have step (a) (ha : a ∈ Y) : Arrow v O a (σ a) := by
    obtain ⟨move,bad⟩ := (mem a).mp ha
    have np : σ a ≠ p := fun eq => bad ((σ.injective (eq.trans slot.symm)) ▸
      (.refl : Home v O i i))
    exact N.mount.strict _ move np
  have sub : Y.map σ.toEmbedding ⊆ Y := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    obtain ⟨move,bad⟩ := (mem b).mp hb
    apply (mem _).mpr
    exact ⟨fun eq => move (σ.injective eq),fun vi => bad (.head (step b hb) vi)⟩
  have ys := eq_of_subset_of_card_le sub (by simp)
  obtain ⟨a,ha,src⟩ := N.trial.clear Y ⟨j,(mem _).mpr ⟨moved,no⟩⟩
  obtain ⟨b,hb,hba⟩ := mem_map.mp (show a ∈ Y.map σ.toEmbedding by rwa [ys])
  apply src b hb
  rw [← hba]
  exact step b hb

theorem all_bidders (slot : σ i = p) (bid : value v j (O j) < value v j (Alt O t g z)) :
    Home v O j i :=
  N.chain_end slot (fun eq => (N.paid_alt j).not_gt (by rw [N.stationary eq];exact bid))

theorem no_return (ij : Home v O i j) (ji : Home v O j i) : i = j := by
  cases (show Walk (Arrow v O) i j from ij) with
  | refl => rfl
  | tail walk edge => exact (no_loop N.trial.clear (ji.trans walk) edge).elim

theorem unique_end (M : Deposit v C rank O p t m h u g c e k z w' B τ)
    (slot : σ i = p) : τ i = p := by
  let j := τ.symm p
  have end' : τ j = p := τ.apply_symm_apply p
  have eq := N.no_return (N.all_bidders slot (M.ends end')) (M.all_bidders end' (N.ends slot))
  rw [← eq];exact end'

theorem after (slot : σ i = p) (ij : Home v O i j) (ji : j ≠ i) : σ j = j := by
  by_contra moved
  exact ji (N.no_return (N.chain_end slot moved) ij)

theorem new_tail (slot : σ i = p) (ji : j ≠ i)
    (price : value v j (O j) < value v j (A j)) :
    Arrow v O j (σ j) ∧ Home v O (σ j) i ∧ A j = O (σ j) := by
  have jp : σ j ≠ p := fun eq => ji (σ.injective (eq.trans slot.symm))
  have moved : σ j ≠ j := fun eq => price.ne (congrArg (value v j) (N.stationary eq).symm)
  have next : σ (σ j) ≠ σ j := fun eq => moved (σ.injective eq)
  refine ⟨N.mount.strict _ moved jp,N.chain_end slot next,?_⟩
  exact (congrFun N.pose.seated_eq j).trans (seated_off jp)

end Deposit
#print axioms Deposit.unique_end
#print axioms Deposit.new_tail
end
end EFXNPlusFive.CommonTopMenu
