import EFXNPlusFive.CommonThreeArc
import EFXNPlusFive.CommonThreePrices

/-! The four deletion heads when the crossed ticket is itself a
source. This transition does not assume an originally paid whole
ticket at rows that changed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem q_reorder : insert y ({b,x,g} : Finset G) = insert b (Alt O t g z) := by
  rw [R0.alt_eq]
  ext c;simp only [mem_insert,mem_singleton];tauto

theorem q_heads (old_K : ∀ n, InX v O p t n → value v n {b,y,g} ≤ value v n (A n))
    (rise : ∀ n, OffThree p t m n → value v n (A n) ≤ value v n (W n))
    (jp : ∀ n, OffThree p t m n → value v n {b,x,g} ≤ value v n (W n)) :
    ∀ n, OffThree p t m n → Heads v n (insert y {b,x,g}) (value v n (W n)) := by
  intro n on'
  rw [R0.q_reorder]
  by_cases tn : Home v O t n
  · exact Heads.raise (R0.home_heads R0.initial n tn) ((R0.pose.rise n).trans (rise n on'))
  intro f hf
  rcases R0.quad_heads_eq hf with eq|eq|eq|eq <;> rw [eq]
  · exact (R0.paid_alt n).trans (rise n on')
  · have paid := R0.nong R0.initial n
    rw [R0.tt,erase_insert (by simp [R0.zx,R0.zy])] at paid
    exact paid.trans ((R0.pose.rise n).trans (rise n on'))
  · exact (old_K n ⟨on'.1.1,tn⟩).trans (rise n on')
  exact jp n on'

theorem q_cap (tr : Home v O t r ∨ r = p) :
    value v r (insert y {b,x,g}) ≤ value v r {h,b} := by
  have bd : b ∉ Alt O t g z :=
    fun yes => disjoint_left.mp (R0.toTwoLow.stock_for_objection R0.zt).2.2.2.1 yes R0.bp
  have price : value v r (Alt O t g z) ≤ v r h := by
    rcases tr with tr|rp
    · exact (R0.low R0.zt R0.pose tr).1.le
    rw [rp];exact (R0.p_alt _).le
  rw [R0.q_reorder,pair_price v r R0.he,add_comm,value,sum_insert bd]
  exact add_le_add le_rfl price

theorem q_pay_p (prot : R0.Protection) (start : Starting v O t m a u d s) :
    Pays v (fun i => v i h) (insert y {b,x,g}) p (v p s) :=
  ⟨(R0.j_pay_p prot start).1,heads_of_ge R0.trial.nn
    ((R0.q_cap (.inr rfl)).trans (R0.private_prices prot start).2.1.le)⟩

theorem q_pay_m : Pays v (fun i => v i h) (insert y {b,x,g}) m (v m w) :=
  ⟨R0.mh,heads_of_ge R0.trial.nn ((R0.q_cap (.inl R0.inside)).trans (R0.dear (.inl rfl)).le)⟩

end Rivals
end EFXNPlusFive.CommonTopMenu
