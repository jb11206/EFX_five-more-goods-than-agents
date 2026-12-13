import EFXNPlusFive.CommonPlainMeet
import EFXNPlusFive.CommonSwapTable

/-! At the old prices, a demand for b+x+w outside the t cone
would have to meet the separate original t demand for a+g.
This uses no inference from the raised price of a moved seat. -/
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

theorem plain_old_l (hm : Home v O t m) (ab : O p = {a,b})
    (mark : Wants v O t {a,g}) (bank : ∀ f ∈ O t, Whole v O {b,f})
    (xt : x ∈ O t) (wt : w ∈ O t) (xw : x ≠ w)
    (out : ¬ Home v O t i) : value v i {b,x,w} ≤ value v i (O i) := by
  apply le_of_not_gt
  intro offer
  have ap : a ∈ O p := by rw [ab];simp
  have bp : b ∈ O p := by rw [ab];simp
  have ne : a ≠ b := by
    intro e'
    have h2 := s.pair
    rw [ab,e'] at h2
    simp at h2
  have ag : a ≠ g := fun e' => s.spare.free p (e' ▸ ap)
  have bg : b ≠ g := fun e' => s.spare.free p (e' ▸ bp)
  have xg : x ≠ g := fun e' => s.spare.free t (e' ▸ xt)
  have wg : w ≠ g := fun e' => s.spare.free t (e' ▸ wt)
  have ax : a ≠ x := fun e' => (distinct s.paid).1 (s.paid.unique _ _ _ ap (e'.symm ▸ xt))
  have aw : a ≠ w := fun e' => (distinct s.paid).1 (s.paid.unique _ _ _ ap (e'.symm ▸ wt))
  have sub : ({x,w} : Finset G) ⊆ O t := by simp [insert_subset,xt,wt]
  have guard : Early.Guarded v O {b,x,w} := by
    intro j
    apply pad_heads s.trial.nn (card_pair xw) ((mono_value s.trial.nn j sub).trans (s.tsource j))
    intro f hf
    rw [pair_comm f b]
    exact bank f (sub hf) j
  have left : ({b,x,w} : Finset G) ⊆ O p ∪ insert g (O t) := by
    simp [insert_subset,xt,wt,bp]
  have right : ({a,g} : Finset G) ⊆ O p ∪ insert g (O t) := by simp [insert_subset,ap]
  apply s.plain_meet hm out offer (fun j _ => guard j) mark (card_pair ag) left right
  apply disjoint_left.mpr
  intro r hr hr'
  simp only [mem_insert,mem_singleton] at hr hr'
  rcases hr with rfl|rfl|rfl
  · exact hr'.elim ne.symm bg
  · exact hr'.elim ax.symm xg
  exact hr'.elim aw.symm wg

end TwoLow

namespace SwapTable
variable {ρ : Equiv.Perm I} (s : SwapTable v C rank O p t m h u g a b x y w z B ρ)
include s

theorem old_X_l (mark : ∃ j, Home v O t j ∧ ¬ Home v O p j ∧ j ≠ t ∧ j ≠ m ∧
      value v j (O j) < value v j {a,g}) (bank : ∀ f ∈ O t, Whole v O {b,f}) :
    ∀ i, InX v O p t i → value v i {b,x,w} ≤ value v i (O i) := by
  obtain ⟨j,tj,_,_,_,offer⟩ := mark
  exact fun _ xi => s.toTwoLow.plain_old_l s.hm s.ab ⟨j,tj,offer⟩ bank s.label s.wt
    (mem_erase.mp s.we).1.symm xi.2

end SwapTable
end EFXNPlusFive.CommonTopMenu
