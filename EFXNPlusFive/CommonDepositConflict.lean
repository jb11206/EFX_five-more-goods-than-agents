import EFXNPlusFive.CommonDepositLow

/-! A single alternate can never pay them all. If every disputed
alternate head is already paid, enlarge the actual exterior ticket
in place, transfer the private label to m, and pay the old inside bid. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

namespace Deposit
variable (N : Deposit v C rank O p t m h u g c e k z w A σ)
include N

theorem conflict : ∃ x ∈ O t, ∃ i, InX v O p t i ∧
    value v i (A i) < value v i (Alt O t g x) := by
  by_contra! no
  have paid (i) : Heads v i (insert g (O t)) (value v i (A i)) := by
    apply quad_heads (N.toTwoLow.spare.free t) ((N.tsource i).trans (N.pose.rise i))
    intro x hx
    by_cases ti : Home v O t i
    · exact (N.alt_home hx i ti).trans (N.pose.rise i)
    by_cases ip : i = p
    · subst i; exact (N.p_alt _).le.trans ((N.setup.cap p).trans (N.pose.rise p))
    exact no x hx i ⟨ip,ti⟩
  obtain ⟨ρ,fm,_,fp,gain⟩ := N.recapture N.pose
    (insert_subset_insert g (erase_subset z (O t))) N.offer.le {h,e}
  let π := (Equiv.swap p m).trans ρ
  let Y := fun i => board O p t m (insert g (O t)) {c,u} {h,e} (π i)
  obtain ⟨_,pm,tm⟩ := distinct N.paid
  have yp : Y p = {h,e} := by simp [π,Y,board,fm,pm.symm,tm.symm]
  have ym : Y m = {w} := by
    have off := N.away_slot
    simp only [mem_insert,mem_singleton,not_or] at off
    simp [π,Y,board,fp,off.1,off.2.1,off.2.2,N.original]
  apply N.trial.no
  apply board_finish N.trial.nn N.paid N.quad.flip.reverse π
  intro i
  change Buys v _ _ _ i (value v i (Y i))
  by_cases ip : i = p
  · rw [ip,yp];exact (N.pay_quad (N.hpay _) N.p_heads).reverse
  by_cases im : i = m
  · rw [im,ym,value,sum_singleton]
    exact (N.pay_quad N.mh (heads_of_ge N.trial.nn N.mquad)).reverse
  have up : value v i (A i) ≤ value v i (Y i) := by
    simpa only [Y,π,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ip im] using gain i im
  exact ((N.pay_quad ((N.setup.cap _).trans (N.pose.rise _)) (paid i)).reverse).mono up

theorem displaced : ∃ x ∈ O t, x ≠ z ∧
    ∃ y B τ, Deposit v C rank O p t m h u g c e k x y B τ := by
  obtain ⟨x,hx,i,ix,bid⟩ := N.conflict
  have xz : x ≠ z := fun eq => (N.paid_alt i).not_gt (eq ▸ bid)
  exact ⟨x,hx,xz,N.deposit hx ix.1 ((N.pose.rise i).trans_lt bid)⟩

end Deposit
#print axioms Deposit.conflict
end
end EFXNPlusFive.CommonTopMenu
