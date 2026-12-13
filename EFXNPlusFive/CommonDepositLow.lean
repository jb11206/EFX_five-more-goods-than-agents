import EFXNPlusFive.CommonDepositFloor

/-! The alternate is paid at the changed assignment, not presumed paid
at all original receipts. The private singleton is preserved through the
actual first crossing. The p-price conclusion uses a second fixed-label
maximisation on the resulting pair. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

namespace Deposit
variable (N : Deposit v C rank O p t m h u g c e k z w A σ)
include N

theorem triggered : ¬ Early.Guarded v A (insert z (O p)) := by
  intro guard
  obtain ⟨V,T⟩ := N.plain_test N.inside N.mixed N.pose (N.parts N.zt)
    (Subset.refl _) (by rw [N.alt_three N.zt]; decide) N.bare N.mh
    (guard_up (N.alt_heads N.zt) N.pose.rise) guard (N.full N.zt N.pose guard)
  apply T.no (Equiv.refl I)
  intro i
  by_cases ip : i = p
  · subst i
    have up := mono_value N.trial.nn p (subset_insert z (O p))
    change Can _ _ _ V p p p
    unfold Can
    rw [T.pool]
    exact ⟨(N.setup.cap p).trans up,Heads.raise (N.alt_heads N.zt p) up,
      self_heads N.trial.nn _ _⟩
  exact T.seats i ip

theorem paid_alt : Whole v A (Alt O t g z) := by
  obtain ⟨a,b,pp,ab,want⟩ := N.arms
  exact (N.first_move N.zt pp ab want N.pose N.triggered).1

theorem p_low : value v p (insert g (O t)) < v p h := by
  obtain ⟨a,b,pp,ab,want⟩ := N.arms
  obtain ⟨B,τ,E,step,_⟩ := N.cross_arm N.zt pp ab want N.pose N.triggered
  have ha : a ∈ O p := by rw [pp]; simp
  have hold := hold_private N.paid N.quiet N.pose (N.parts N.zt)
    (by rw [N.alt_three N.zt];decide) N.bare (σ.apply_symm_apply p) step
  obtain ⟨P,Q,U,ρ,plain⟩ := plain_choose (fun B => B p = {w}) E (N.side_parts N.zt pp ab)
    (card_pair (N.distinct_pt ha N.zt)) (N.seed N.pose (subset_insert b _)) hold
  exact N.plain_pg_low N.inside N.mixed plain N.quiet N.mh

theorem p_alt (x : G) : value v p (Alt O t g x) < v p h :=
  lt_of_le_of_lt (mono_value N.trial.nn p (insert_subset_insert g (erase_subset x (O t)))) N.p_low

theorem p_dear (qx : q = e ∨ q = z) : value v p {h,q} < v p w := by
  apply lt_of_not_ge
  intro cheap
  have hq : h ≠ q := by
    rcases qx with rfl|rfl
    · exact N.he
    exact N.hz_ne N.zt
  have qc : q ∈ C := by
    rcases qx with rfl|rfl
    · exact N.pc N.ep
    exact N.tc N.zt
  have sub : ({h,q} : Finset G) ⊆ {z,h,e} := by
    rcases qx with rfl|rfl <;> simp [subset_iff]
  have patch := (N.spent N.zt).trim (by rw [N.alt_three N.zt];decide)
    (card_pair N.cu).ge (card_pair hq).ge sub
  obtain ⟨ρ,fm,_,fp,gain⟩ := N.recapture N.pose (Subset.refl _) N.offer.le {h,q}
  let π := (Equiv.swap p m).trans ρ
  let Y := fun i => board O p t m (Alt O t g z) {c,u} {h,q} (π i)
  have yp : Y p = {h,q} := by
    simp [π,Y,board,fm,(distinct N.paid).2.1.symm,(distinct N.paid).2.2.symm]
  have ym : Y m = {w} := by
    have off := N.away_slot
    simp only [mem_insert,mem_singleton,not_or] at off
    simp [π,Y,board,fp,off.1,off.2.1,off.2.2,N.original]
  have keep (i : I) (im : i ≠ m) : value v i (A i) ≤ value v i (Y i) := by
    by_cases ip : i = p
    · rw [ip,yp,N.bare,value,sum_singleton];exact cheap
    simpa only [Y,π,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ip im] using gain i im
  have pay (i : I) : v i h ≤ value v i (Y i) ∧
      Buys v (Alt O t g z) {c,u} {h,q} i (value v i (Y i)) := by
    have high : v i h ≤ value v i (Y i) := by
      by_cases im : i = m
      · rw [im,ym,value,sum_singleton];exact N.mh
      exact (N.setup.cap i).trans ((N.pose.rise i).trans (keep _ im))
    refine ⟨high,?_,Heads.raise (N.at_high (N.pc N.cp) N.uc _) high,
      Heads.raise (N.at_high N.toTwoLow.h_core qc _) high⟩
    by_cases im : i = m
    · subst i
      exact heads_of_ge N.trial.nn ((N.low N.zt N.pose N.inside).1.le.trans high)
    exact Heads.raise (N.alt_heads N.zt i) ((N.pose.rise i).trans (keep _ im))
  obtain ⟨_,paid⟩ := patch.paid_board N.trial.nn N.paid N.highest π pay
  apply N.bare_free paid N.wc
  intro i
  change v i w ≤ value v i (Y i)
  by_cases im : i = m
  · rw [im,ym,value,sum_singleton]
  exact (N.current i).trans (keep _ im)

end Deposit
#print axioms Deposit.p_low
#print axioms Deposit.paid_alt
#print axioms Deposit.p_dear
end
end EFXNPlusFive.CommonTopMenu
