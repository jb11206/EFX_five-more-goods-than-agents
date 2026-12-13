import EFXNPlusFive.CommonLastPrices

/-! The actual final return in [999]. All four deletions of T+g
are handled explicitly; the present J holder is allowed to finish
below its old utility only after these bills have been discharged. -/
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

theorem last_heads (D : Pose v O p t m {h,b} {u,w,g} A σ) (hd : σ d = m)
    (tt : O t = {r,s,w}) (price : value v t {a,s,r} < value v t {u,w})
    (gain : max (value v d {h,u}) (value v d {u,w,b}) < value v d {u,w,g})
    (guard : Early.Guarded v A {a,s,r}) (M : Whole v A {h,u}) :
    v d h ≤ value v d {a,u} ∧ Heads v d (insert g (O t)) (value v d {a,u}) := by
  obtain ⟨rt,st,wt,rs,rw',sw⟩ := F.last_distinct tt
  obtain ⟨cost,high⟩ := F.last_demand D hd wt gain
  have head := (le_max_right ..).trans_lt high
  obtain ⟨rpay,spay⟩ := F.last_both D hd tt guard M cost
  have last := F.last_remaining D hd tt price guard M cost head rpay spay
  have gr := (F.tg rt).symm
  have gs := (F.tg st).symm
  have gw := (F.tg wt).symm
  refine ⟨(atom_le F.trial.nn d (by simp)).trans head.le,?_⟩
  intro x hx
  rcases mem_insert.mp hx with eq|xt
  · rw [eq,erase_insert (F.toTwoLow.spare.free t)]
    exact ((le_max_left ..).trans_lt high).le
  rw [erase_insert_of_ne (F.tg xt).symm,tt]
  rw [tt,mem_insert,mem_insert,mem_singleton] at xt
  rcases xt with eq|eq|eq
  · subst x
    rw [erase_insert (show r ∉ ({s,w} : Finset G) by simp [rs,rw']),
      triple_price v d gs gw sw]
    linarith only [spay]
  · subst x
    rw [erase_insert_of_ne rs,erase_insert (show s ∉ ({w} : Finset G) by simp [sw]),
      triple_price v d gr gw rw']
    linarith only [rpay]
  subst x
  rw [erase_insert_of_ne rw',erase_insert_of_ne sw,erase_singleton,insert_empty_eq,
    triple_price v d gr gs rs,← add_assoc]
  exact last

theorem last_menu (D : Pose v O p t m {h,b} {u,w,g} A σ)
    (tt : O t = {r,s,w}) (price : value v t {a,s,r} < value v t {u,w})
    (gain : max (value v (σ.symm m) {h,u}) (value v (σ.symm m) {u,w,b}) <
      value v (σ.symm m) {u,w,g})
    (guard : Early.Guarded v A {a,s,r}) (M : Whole v A {h,u})
    (tripl : ∀ x ∈ O t, Whole v A (Ticket O t g x)) : False := by
  obtain ⟨high,bill⟩ := F.last_heads D (σ.apply_symm_apply m) tt price gain guard M
  have top : v t h ≤ value v t (insert g (O t)) :=
    ((atom_le F.trial.nn t (by simp)).trans F.oldM).trans
      (mono_value F.trial.nn t (subset_insert ..))
  exact F.last_exchange D (σ.apply_symm_apply m) F.last_four
    (F.last_quad_guard D.rise tripl)
    (guard_up (F.toTwoLow.pair_guarded (F.pc F.ap) F.uc) D.rise)
    top high (Heads.raise (F.toTwoLow.at_high (F.pc F.ap) F.uc t) top) bill

end Flip
#print axioms Flip.last_menu
end
end EFXNPlusFive.CommonTopMenu
