import EFXNPlusFive.CommonPlainReq

/-! The actual triple avoiding the mixed claimant's arm pays every
g+T pair. Its receipt is still at least the chosen pair-state price
in every coordinate. -/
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

theorem plain_guard_g (hm : Home v O t m) (ab : O p = {a,b}) (zc : z ∉ C)
    (quiet : ∀ j, j ≠ p → v j z ≤ value v j (O j)) (cap : v m h ≤ v m z)
    (d : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (gate : Wants v O t {a,u}) (xt : x ∈ O t)
    (seat : PlainSeat v O p t m h z A {b,g,x})
    (pose : Pose v O p t m {b,g,x} (O m) B τ) (rise : Rise v A B) (bare : B p = {z}) :
    ∀ f ∈ O t, Whole v B {f,g} := by
  have ap : a ∈ O p := by rw [ab];simp
  have bp : b ∈ O p := by rw [ab];simp
  have cost : Early.Guarded v B {b,g,x} := fun i => Heads.raise (seat.bill i) (rise i)
  have dc : 2 ≤ ({b,g,x} : Finset G).card := by rw [s.swapped_size bp xt];decide
  intro f ft j
  by_cases tj : Home v O t j
  · exact (s.shut_x ft j tj).trans (pose.rise j)
  by_cases jp : j = p
  · subst j; exact (s.no_p_g ft).trans (pose.rise p)
  by_cases fx : f = x
  · subst f
    have bg : b ≠ g := fun eq => s.spare.free p (eq ▸ bp)
    have bx : b ≠ x := fun eq => (distinct s.paid).1 (s.paid.unique _ _ _ bp (eq.symm ▸ xt))
    have member := cost j b (by simp)
    rw [erase_insert (by simp [bg,bx] : b ∉ ({g,x} : Finset G)),pair_comm g x] at member
    exact member
  apply le_of_not_gt
  intro want
  have af : a ≠ f := fun eq => (distinct s.paid).1 (s.paid.unique _ _ _ ap (eq.symm ▸ ft))
  have three := s.swapped_other_size ap xt
  have fh : f ∈ insert a ((O t).erase x) := mem_insert_of_mem (mem_erase.mpr ⟨fx,ft⟩)
  obtain ⟨e,_,_,_,eq⟩ := third_label three (mem_insert_self ..) fh af
  have pa := s.swapped_parts ab xt
  rw [eq] at pa three
  rw [pair_comm f g] at want
  exact s.plain_g_request hm ap gate zc quiet cap d pose rise bare pa three dc cost seat.low
    ft ⟨jp,tj⟩ want

theorem plain_triple_g (hm : Home v O t m) (ab : O p = {a,b}) (zc : z ∉ C)
    (quiet : ∀ j, j ≠ p → v j z ≤ value v j (O j)) (cap : v m h ≤ v m z)
    (d : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (gate : Wants v O t {a,u}) (xt : x ∈ O t)
    (seat : PlainSeat v O p t m h z A {b,g,x}) :
    ∃ B τ, Pose v O p t m {b,g,x} (O m) B τ ∧ Rise v A B ∧ B p = {z} ∧
      ∀ f ∈ O t, Whole v B {f,g} := by
  obtain ⟨B,τ,pose,bare,rise⟩ := seat.mount
  exact ⟨B,τ,pose,rise,bare,s.plain_guard_g hm ab zc quiet cap d gate xt seat pose rise bare⟩

end TwoLow
end EFXNPlusFive.CommonTopMenu
