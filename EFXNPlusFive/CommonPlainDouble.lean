import EFXNPlusFive.CommonPlainBank

/-! In the two-triple case the original pair may be enlarged on its
true holder. The two triples then admit separate physical mounts at
the same old floors with the same private sponsor. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

structure PlainSeat (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (h z : G) (A : I → Finset G) (K : Finset G) : Prop where
  mount : ∃ B τ, Pose v O p t m K (O m) B τ ∧ B p = {z} ∧ Rise v A B
  strict : ∃ j, ¬ Home v O t j ∧ value v j (O j) < value v j K
  low : ∀ j, j = p ∨ Home v O t j → value v j K < v j h
  bill : Early.Guarded v A K
  original : ∀ j, Home v O t j → Heads v j K (value v j (O j))

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_old_buyer (pose : Pose v O p t m P (O m) A σ)
    (sub : P ⊆ C) (two : 2 ≤ P.card) (bare : A p = {z}) (hm : Home v O t m) :
    ∃ j, ¬ Home v O t j ∧ value v j (O j) < value v j P := by
  let j := σ.symm p
  have slot : σ j = p := σ.apply_symm_apply _
  have out : ¬ Home v O t j := by
    intro home
    have reach : Home v O t p := ((pose.frozen _ home).symm.trans slot) ▸ home
    exact (distinct s.paid).1 (s.psource.no_entry reach).symm
  have jp : j ≠ p := by
    intro eq
    rw [← pose.left slot,eq,bare,card_singleton] at two
    omega
  have jt : j ≠ t := fun e => out (e ▸ (.refl : Home v O t t))
  have jm : j ≠ m := fun e => out (e.symm ▸ hm)
  obtain ⟨y,yc,old⟩ := s.paid.bare j (by simp [jp,jt,jm])
  have miss : A j ≠ O j := by
    intro eq
    exact yc (sub (by rw [← pose.left slot,eq,old];simp))
  exact ⟨j,out,by rw [← pose.left slot];exact (pose.more j).resolve_left miss⟩

theorem plain_double (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (sh : PlainShift v C O p t m h (fun A => A p = {z}) P Q A σ K x B τ)
    (quiet : ∀ k, k ≠ p → v k z ≤ value v k (O k)) (big : v m h ≤ v m z) :
    PlainSeat v O p t m h z A K ∧ PlainSeat v O p t m h z A (insert x P) := by
  have d := sh.chosen
  have pa := d.parts.complement sh.remain sh.xk
  have pre := sh.prepaid (s.inside_setup hm) (hold_private s.paid quiet)
  have low := s.shift_centre_low hm bad sh quiet big
  have tick : 2 ≤ K.card := by rw [sh.triple];decide
  have market := s.plain_old_buyer sh.pose pa.swap.core_middle tick sh.keep hm
  constructor
  · refine ⟨⟨B,τ,sh.pose,sh.keep,sh.step.better.rise⟩,market,?_,sh.before,?_⟩
    · rintro j (rfl|tj)
      · exact low.1
      exact (sh.low _ tj).1
    intro j tj
    rw [← d.pose.home j tj];exact sh.before j
  let r := σ.symm p
  have xc := pa.core_middle (mem_insert_self x _)
  have slot : σ r = p := σ.apply_symm_apply _
  have strict : value v r (A r) < value v r (insert x P) := by
    rw [d.pose.left slot]
    simp only [value,sum_insert sh.xp]
    exact lt_add_of_pos_left _ (s.trial.pos r x xc)
  obtain ⟨W,act⟩ := give d.pose.clear (.refl : Walk (Away v O t A) r r) sh.src.1 strict
  obtain ⟨ρ,mount⟩ := d.pose.shift_left slot act
  have hold := hold_private s.paid quiet d.pose d.parts d.pair.ge d.keep slot act
  refine ⟨⟨W,ρ,mount,hold,act.better.rise⟩,⟨r,sh.src.1,(d.pose.rise r).trans_lt strict⟩,?_,pre,?_⟩
  · rintro j (rfl|tj)
    · exact low.2
    exact (sh.low _ tj).2
  intro j tj
  rw [← d.pose.home j tj];exact pre j

theorem plain_no_pg (hm : Home v O t m) (cp : c ∈ O p) (off : ¬ Home v O t i) :
    value v i {c,g} ≤ value v i (O i) := by
  have cg : c ≠ g := fun e => s.spare.free p (e ▸ cp)
  have sub : ({c,g} : Finset G) ⊆ insert g (O p) := by simp [insert_subset,cp]
  have inside := sub.trans (insert_subset s.spare.mem (s.paid.active p (by simp)).2)
  exact s.trial.no_local (by simp) s.spare.mem s.spare.free sub (card_pair cg).ge
    (pair_guard inside (card_pair cg) s.paid.paid) (s.plain_origin hm off)

theorem plain_bg (hm : Home v O t m) (bp : b ∈ O p)
    (seat : PlainSeat v O p t m h z A K) (sub : K ⊆ O p ∪ insert g (O t))
    (bk : b ∉ K) (gk : g ∉ K) : Whole v O {b,g} := by
  intro j
  by_cases off : ¬ Home v O t j
  · exact s.plain_no_pg hm bp off
  apply le_of_not_gt
  intro ask
  have bg : b ≠ g := fun e => s.spare.free p (e ▸ bp)
  obtain ⟨i,io,bid⟩ := seat.strict
  exact s.plain_meet hm io bid seat.original (T := {b,g}) ⟨j,of_not_not off,ask⟩
    (card_pair bg) sub (by simp [insert_subset,bp]) (by simp [bk,gk])

end TwoLow
end EFXNPlusFive.CommonTopMenu
