import EFXNPlusFive.CommonLastBills

/-! The second board in [999] charges its smaller remaining pad to
t. Noncompletion at the current J holder then forces a whole-price
bound for both three-label heads containing w and g. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}
  {b z x y w : G} {d : I} {Q J : Finset G}

namespace Flip
variable (F : Flip v C rank O p t m h u g z a b)
include F

theorem last_secondary (D : Pose v O p t m {h,b} {u,w,g} A σ) (hd : σ d = m)
    (tt : O t = {r,s,w}) (order : v d r ≤ v d s)
    (guard : Early.Guarded v A {a,s,r}) (M : Whole v A {h,u})
    (cost : v d h < v d w + v d g) :
    v d w + v d g + v d s < value v d {a,u} := by
  obtain ⟨rt,st,wt,_,_,sw⟩ := F.last_distinct tt
  have pay : value v d {w,g,s} = v d w + v d g + v d s := by
    rw [triple_price v d (F.tg wt) sw.symm (F.tg st).symm,add_assoc]
  have top : v d h ≤ value v d {w,g,s} := by
    rw [pay]
    exact cost.le.trans (le_add_of_nonneg_right (F.trial.nn d s))
  have big (x : G) (xc : x ∈ C) (xr : x ≠ r) : value v d {x,r} ≤ value v d {w,g,s} := by
    rw [pair_price v d xr,pay]
    exact add_le_add ((F.highest.best d x xc).trans cost.le) order
  have au : value v t {a,u} ≤ value v t {a,u,r} :=
    mono_value F.trial.nn t (by intro j hj;simp only [mem_insert,mem_singleton] at hj ⊢;tauto)
  have ht : Heads v t {w,g,s} (value v t {a,u,r}) := by
    have wg : w ∈ insert b (insert g (O t)) := by simp [wt]
    have sg : s ∈ insert b (insert g (O t)) := by simp [st]
    have gg : g ∈ insert b (insert g (O t)) := by simp
    exact three_bills F.trial.nn (F.tg st).symm ((F.six_cap wg gg).trans au)
      ((F.six_cap wg sg).trans au) ((F.six_cap gg sg).trans au)
  rw [← pay]
  apply lt_of_not_ge
  intro cheap
  exact F.last_exchange D hd (F.last_three tt) (F.last_t_guard D.rise M tt guard)
    (F.last_d_guard D.rise st wt) (F.high.le.trans au) top ht
    (three_bills F.trial.nn (F.tu rt).symm cheap
      (big a (F.pc F.ap) (F.pt_ne F.ap rt)) (big u F.uc (F.tu rt).symm))

theorem last_both (D : Pose v O p t m {h,b} {u,w,g} A σ) (hd : σ d = m)
    (tt : O t = {r,s,w}) (guard : Early.Guarded v A {a,s,r}) (M : Whole v A {h,u})
    (cost : v d h < v d w + v d g) :
    v d w + v d g + v d r < value v d {a,u} ∧
      v d w + v d g + v d s < value v d {a,u} := by
  rcases le_total (v d r) (v d s) with rs|sr
  · have bound := F.last_secondary D hd tt rs guard M cost
    exact ⟨(add_le_add le_rfl rs).trans_lt bound,bound⟩
  rw [insert_comm r s] at tt
  rw [pair_comm s r] at guard
  have bound := F.last_secondary D hd tt sr guard M cost
  exact ⟨bound,(add_le_add le_rfl sr).trans_lt bound⟩

/-- The remaining g+r+s head is covered too, since if it were dear
the first board would pay all three heads of J at d. -/
theorem last_remaining (D : Pose v O p t m {h,b} {u,w,g} A σ) (hd : σ d = m)
    (tt : O t = {r,s,w}) (price : value v t {a,s,r} < value v t {u,w})
    (guard : Early.Guarded v A {a,s,r}) (M : Whole v A {h,u})
    (cost : v d h < v d w + v d g)
    (base : value v d {h,g} < value v d {a,u})
    (rpay : v d w + v d g + v d r < value v d {a,u})
    (spay : v d w + v d g + v d s < value v d {a,u}) :
    v d g + v d r + v d s ≤ value v d {a,u} := by
  obtain ⟨rt,st,wt,rs,_,_⟩ := F.last_distinct tt
  apply le_of_not_gt
  intro over
  have au := pair_price v d (F.au F.ap)
  rw [au] at over rpay spay
  rw [pair_price v d F.toTwoLow.hg,au] at base
  have ucap := F.highest.best d u F.uc
  have wcap := F.highest.best d w (F.tc wt)
  have AS := triple_price v d (F.pt_ne F.ap st) (F.pt_ne F.ap rt) rs.symm
  have aabove : v d w < v d a := by linarith only [cost,rpay,spay,over,ucap]
  have hg : v d h + v d g ≤ value v d {a,s,r} := by
    rw [AS]
    linarith only [over,base,ucap]
  have hw : v d h + v d w ≤ value v d {a,s,r} := by
    rw [AS]
    linarith only [over,base,aabove]
  apply F.last_swap_block D hd tt price guard M ((le_add_of_nonneg_right (F.trial.nn d g)).trans hg)
  apply three_bills F.trial.nn (F.tg wt)
  · rw [pair_price v d (F.tu wt).symm];exact (add_le_add ucap le_rfl).trans hw
  · rw [pair_price v d F.ug];exact (add_le_add ucap le_rfl).trans hg
  rw [pair_price v d (F.tg wt)];exact (add_le_add wcap le_rfl).trans hg

end Flip
#print axioms Flip.last_both
#print axioms Flip.last_remaining
end
end EFXNPlusFive.CommonTopMenu
