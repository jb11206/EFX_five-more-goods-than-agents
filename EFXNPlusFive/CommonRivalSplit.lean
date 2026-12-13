import EFXNPlusFive.CommonDepositPurse
import EFXNPlusFive.CommonRivalBare
import EFXNPlusFive.CommonAltStage

/-! Central split with two genuine exterior sponsors. No ordering of the
two released labels is presumed, and only the padded one is exposed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
variable {L pad : G} {V : I → Finset G}
namespace Deposit
variable (D : Deposit v C rank O p t m h u g c e k z w A σ)
include D

theorem two_way (rack : Rack v (fun l => v l h) J p m {w,L,pad} V)
    (padC : pad ∈ C) (Lc : L ∉ C) (wl : w ≠ L)
    (pay : ∀ l, Other p m l → value v l (A l) ≤ value v l (V l))
    (paidL : ∀ l, l ≠ p → v l L ≤ value v l (A l))
    (cut : value v p (O p) < v p L ∨ v m w < v m L)
    (pJ : Heads v p J (value v p (O p))) (mJ : Heads v m J (v m w)) : False := by
  have wc : w ≠ pad := fun eq => D.wc (eq.symm ▸ padC)
  have lc : L ≠ pad := fun eq => Lc (eq.symm ▸ padC)
  have pp : Pays v (fun l => v l h) J p (value v p (O p)) := ⟨D.setup.cap p,pJ⟩
  have mm : Pays v (fun l => v l h) J m (v m w) := ⟨D.mh,mJ⟩
  have outw (l) (ol : Other p m l) := (D.current l).trans (pay l ol)
  have outL (l) (ol : Other p m l) := (paidL l ol.1).trans (pay l ol)
  have cap (l) := D.highest.best l _ padC
  apply D.trial.no
  by_cases mw : v m w < v m L
  · rw [show ({w,L,pad} : Finset G) = {w,pad,L} by ext;simp only [mem_insert,mem_singleton];tauto] at rack
    exact singleton_and_pad D.trial.nn rack.flip wl.symm lc cap (mm.mono mw.le)
      (pp.mono D.price.le) mw.le (fun i oi => outw i oi.symm)
  have pl := cut.resolve_right mw
  rw [show ({w,L,pad} : Finset G) = {L,pad,w} by ext;simp only [mem_insert,mem_singleton];tauto] at rack
  exact singleton_and_pad D.trial.nn rack.flip wl wc cap mm (pp.mono pl.le) (le_of_not_gt mw) (fun i oi => outL i oi.symm)

end Deposit
#print axioms Deposit.two_way
end
end EFXNPlusFive.CommonTopMenu
