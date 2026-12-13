import EFXNPlusFive.CommonPlainForced

/-! Every b-plus-T pair is paid at every original receipt. The
argument uses genuine competing home marks; no all-exterior floor is
transported back to the original home region. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_b_objection (hm : Home v O t m)
    (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (ab : O p = {a,b}) (mark : Wants v O t {a,g})
    (opp : Wants v O t {b,x}) : False := by
  let base := s.inside_setup hm
  have bad := s.inside_mixed_closed hm hx bid
  obtain ⟨z,A,σ,pose,bare,_,_,big⟩ := s.plain_sponsor hm hx bid
  obtain ⟨whole,J,k,r,B,sub,jc,guard,out,want,_,step,slot⟩ :=
    s.plain_forced hm bad hx pose bare big
  obtain ⟨pj,_,y,yt,yx,eq,yj⟩ := s.plain_fixed_request hm ab mark hx opp pose sub guard out want
  have xg : x ≠ g := fun e => s.spare.free t (e ▸ hx)
  have two := card_pair xg
  let N : Finset G := insert y {x,g}
  have parts := s.plain_g_parts hx
  have final := parts.complement eq yj
  have old := s.plain_old_g hm ab hx opp yt yx
  have paid : Early.Guarded v A N := by
    intro j
    apply pad_heads s.trial.nn two (whole j)
    intro w hw
    rcases mem_insert.mp hw with h'|h'
    · rw [h']
      have pair : ({x,y} : Finset G) ⊆ O t := by simp [insert_subset,hx,yt]
      exact (mono_value s.trial.nn j pair).trans ((s.tsource j).trans (pose.rise j))
    rw [mem_singleton.mp h',pair_comm g y]
    exact (old j).trans (pose.rise j)
  obtain ⟨τ,post⟩ := pose.shift_left slot step
  have payJ : Early.Guarded v B J := fun j => Heads.raise (guard j) (step.better.rise j)
  have payN : Early.Guarded v B N := fun j => Heads.raise (paid j) (step.better.rise j)
  have raise : value v r (A r) ≤ value v r N := by
    rw [pose.left slot]
    exact mono_value s.trial.nn r (subset_insert _ _)
  have stock := base.stock parts two.ge sub jc (by rw [eq];simp : y ∈ O p ∪ (O t).erase x) yj
  have prior := base.prior pose stock two guard
  have low := base.full_low post final payJ payN
    ⟨r,((base.cap r).trans (pose.rise r)).trans raise,Heads.raise (guard r) raise⟩ (.inr ⟨A,prior⟩)
  obtain ⟨_,test⟩ := s.plain_test hm bad pose final.swap (subset_insert y _) two.ge bare big
    paid guard (fun i hi => (low i hi).symm)
  have high := (base.cap p).trans (mono_value s.trial.nn p pj)
  obtain ⟨_,_,_,_,_,_,_,_,_,below⟩ := s.plain_inlet hm hx bid
  have nsub : N ⊆ insert g (O t) := by simp [N,insert_subset,hx,yt]
  have cheap := (mono_value s.trial.nn p nsub).trans below.le
  exact not_lt_of_ge high (test.below s.trial.nn (cheap.trans high))

theorem plain_b_bank (hm : Home v O t m)
    (hx : x ∈ O t) (bid : value v i (O i) < value v i {x,g})
    (ab : O p = {a,b}) (ne : a ≠ b) (mark : Wants v O t {a,g}) :
    ∀ y ∈ O t, Whole v O {b,y} := by
  intro y yt k
  by_cases out : ¬ Home v O t k
  · exact s.plain_b_left hm ab ne mark yt out
  apply le_of_not_gt
  intro strict
  have opp : Wants v O t {b,y} := ⟨k,of_not_not out,strict⟩
  by_cases eq : x = y
  · exact s.plain_b_objection hm hx bid ab mark (eq.symm ▸ opp)
  exact not_lt_of_ge (s.plain_old_g hm ab yt opp hx eq i) bid

end TwoLow
end EFXNPlusFive.CommonTopMenu
