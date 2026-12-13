import EFXNPlusFive.CommonFork

/-! When nobody other than p asks for an alternate, one of the
two genuine assignments of the four-set and the h-pair completes.
Hence an actual positive complaint outside the t cone is forced. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

namespace Fork
variable (F : Fork v C rank O p t m h u g c e k)
include F

theorem turn (parts : Parts C P {c,u} H)
    (ppay : Buys v P {c,u} H p (value v p P))
    (mpay : Buys v P {c,u} H m (value v m H))
    (others : ∀ i, i ≠ p → i ≠ m → Buys v P {c,u} H i (value v i (O i))) : False := by
  obtain ⟨ρ,rt⟩ := route (show Clear (Arrow v O) from F.trial.clear) F.home
  obtain ⟨pt,pm,tm⟩ := distinct F.paid
  have fp := fix_source rt F.psource pt.symm
  have fm : ρ m = m := by by_contra n;exact F.avoid (rt.along _ n).2
  apply F.trial.no
  apply board_finish F.trial.nn F.paid parts ρ
  intro i
  by_cases ip : i = p
  · simpa [ip,fp,board] using ppay
  by_cases im : i = m
  · simpa [im,fm,board,pm.symm,tm.symm] using mpay
  apply (others i ip im).mono
  by_cases ik : i = k
  · simpa [ik,rt.endslot,board,pt.symm] using F.offer.le
  have np : ρ i ≠ p := fun e' => ip (ρ.injective (e'.trans fp.symm))
  have nt : ρ i ≠ t := fun e' => ik (ρ.injective (e'.trans rt.endslot.symm))
  have nm : ρ i ≠ m := fun e' => im (ρ.injective (e'.trans fm.symm))
  simp only [board,ite_eq_right np,ite_eq_right nt,ite_eq_right nm]
  rcases rt.loose i ik with eq|strict
  · rw [eq]
  exact le_of_lt strict

theorem pay_quad {r' : ℝ} (cap : v i h ≤ r') (pay : Heads v i (insert g (O t)) r') :
    Buys v {h,e} {c,u} (insert g (O t)) i r' :=
  ⟨Heads.raise (F.at_high F.toTwoLow.h_core (F.pc F.ep) _) cap,
    Heads.raise (F.at_high (F.pc F.cp) F.uc _) cap,pay⟩

theorem claimant :
    ∃ z ∈ O t, ∃ i, i ≠ p ∧ ¬ Home v O t i ∧
      value v i (O i) < value v i (Alt O t g z) := by
  by_contra! no
  have pay (i) (ip : i ≠ p) :
      Buys v {h,e} {c,u} (insert g (O t)) i (value v i (O i)) := by
    apply F.pay_quad (F.setup.cap i)
    apply quad_heads (F.toTwoLow.spare.free t) (F.tsource i)
    intro x hx
    by_cases ti : Home v O t i
    · exact F.alt_home hx i ti
    exact no x hx i ip ti
  by_cases high : v m h ≤ value v m (insert g (O t))
  · exact F.turn F.quad.flip (F.pay_quad (F.hpay p) F.p_heads)
      (F.pay_quad high (self_heads F.trial.nn _ _)) (fun i ip _ => pay i ip)
  obtain ⟨z,hz,i,bid⟩ := F.toTwoLow.alternate_buyer
  have off : ¬ Home v O t i := fun ti => (F.alt_home hz i ti).not_gt bid
  have ip : i = p := by by_contra np;exact (no z hz i np off).not_gt bid
  subst i
  have up := mono_value F.trial.nn p (insert_subset_insert g (erase_subset z (O t)))
  have big := (F.setup.cap p).trans (bid.le.trans up)
  exact F.turn F.quad.flip.reverse (F.pay_quad big (self_heads F.trial.nn _ _)).reverse
    (F.pay_quad (F.hpay m)
      (heads_of_ge F.trial.nn ((le_of_not_ge high).trans (F.hpay m)))).reverse
    (fun i ip _ => (pay i ip).reverse)

end Fork
#print axioms Fork.claimant
end
end EFXNPlusFive.CommonTopMenu
