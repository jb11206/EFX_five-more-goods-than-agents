import EFXNPlusFive.CommonHighStock

/-! Weave the actual exterior J,H_g movement and interior mixed
movement. Neither side is represented by a scalar price only.
Slot l = τ r originally held the bare z and becomes the terminal
z+x. The final swap makes that terminal physically sit at m. -/
namespace EFXNPlusFive.CommonHigh
open Finset CommonTopMenu CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C J K : Finset G} {O A B : I → Finset G}
  {h u g a b x y z : G} {p t m k i j r : I} {rank : I → ℕ} {μ τ : Equiv.Perm I}

structure Mixing (v : I → G → ℝ) (O : I → Finset G)
    (p m : I) (a u : G) (μ : Equiv.Perm I) : Prop where
  fixed : ∀ i, i = m ∨ ¬ Home v O p i → μ i = i
  rise : Rise v O (seated O p {a,u} μ)

namespace Supply
variable (s : Supply v C rank O p t m k h u g a b J B τ r z A)
include s

theorem weave (mixed : Mixing v O p m a u μ) (xt : x ∈ insert b (O t)) (xj : x ∉ J) :
    ∃ F j, Reserve C J F m j z x ∧
      (∀ i, i ≠ m → value v i (B i) ≤ value v i (F i)) ∧
      (∀ i, ¬ Home v O p i →
        i = j ∨ F i = {h,g} ∨
          ∃ q, F i = {q} ∧ q ∉ C ∧ HasBare v O p C O (F i) ∧ HasBare v O p C B (F i)) := by
  obtain ⟨ω,pin,move⟩ := s.shift.route
  let l := τ r
  obtain ⟨out,old,_⟩ := s.prior_label
  have U := s.toFrame.paid
  obtain ⟨pt,pm,tm⟩ := distinct U
  obtain ⟨_,lt,lm⟩ := old_pure U old s.pure
  let α := ((ω.trans τ).trans μ).trans (Equiv.swap l m)
  let V := spliced O p t m l {a,u} J {h,g} z x
  let F := V ∘ α
  have pinM : μ m = m := mixed.fixed m (.inl rfl)
  have hole : α m = l := by simp [α,pin m s.inside,s.before.frozen m s.inside,pinM]
  have stock : Reserve C J F m (α.symm t) z x :=
    reserve_splice U (fun _ => s.stock xt xj) ⟨s.width,s.upper⟩
      (card_pair s.au) (card_pair s.hg) old s.pure hole
  have home (i : I) (hi : Home v O p i) (im : i ≠ m) :
      value v i (B i) ≤ value v i (F i) := by
    have live : Home v O p (μ i) := by
      by_contra away
      have eq : μ i = i := μ.injective (mixed.fixed (μ i) (.inr away))
      exact away (eq.symm ▸ hi)
    have nm : μ i ≠ m := fun e => im (μ.injective (e.trans pinM.symm))
    have nt : μ i ≠ t := fun e => s.t_out (e ▸ live)
    have nl : μ i ≠ l := fun e => out (show Home v O p l from e ▸ live)
    have seat : α i = μ i := by
      simp [α,pin i hi,s.before.frozen i hi,Equiv.swap_apply_of_ne_of_ne nl nm]
    have same : F i = seated O p {a,u} μ i := by
      simp only [F,Function.comp_apply,seat,V,spliced,Function.update_of_ne nl,board,
        ite_eq_right nt,ite_eq_right nm,seated,swapIn]
    rw [same,s.before.home i hi]
    exact mixed.rise i
  have exterior (i : I) (away : ¬ Home v O p i) :
      F i = A i ∧ (i = α.symm t ∨ F i = {h,g} ∨
        ∃ q, F i = {q} ∧ q ∉ C ∧ HasBare v O p C O (F i) ∧ HasBare v O p C B (F i)) := by
    have zi := pin.out away
    have zo := s.before.frozen.out zi
    have zm : τ (ω i) ≠ m := fun e => zo (e.symm ▸ s.inside)
    have zp : τ (ω i) ≠ p := fun e => zo (e.symm ▸ (.refl : Home v O p p))
    have slot : α i = Equiv.swap l m (τ (ω i)) := by
      simp [α,mixed.fixed _ (.inr zo)]
    by_cases ir : ω i = r
    · have left : α i = m := by rw [slot,ir];exact Equiv.swap_apply_left _ _
      have pick : F i = {h,g} := by simp [F,V,spliced,left,show m ≠ l from lm.symm,
        board,pm.symm,tm.symm]
      exact ⟨by simp [pick,move,ir],.inr (.inl pick)⟩
    have nl : τ (ω i) ≠ l := fun e => ir (τ.injective e)
    rw [Equiv.swap_apply_of_ne_of_ne nl zm] at slot
    have cur : A i = B (ω i) := by simp [move,ir]
    by_cases it : τ (ω i) = t
    · have hit : i = α.symm t := α.eq_symm_apply.mpr (slot.trans it)
      exact ⟨by rw [hit,stock.ticket,← hit,cur,s.before.left it],.inl hit⟩
    obtain ⟨_,prior,q,qc,eq⟩ := s.origin zi it
    have here : F i = O (τ (ω i)) := by simp [F,V,spliced,slot,nl,board,zp,it,zm]
    exact ⟨here.trans (prior.symm.trans cur.symm),.inr (.inr
      ⟨q,here.trans eq,qc,s.owners zi it eq (by simp [here,eq])⟩)⟩
  refine ⟨F,α.symm t,stock,?_,fun i hi => (exterior i hi).2⟩
  intro i im
  by_cases hi : Home v O p i
  · exact home i hi im
  rw [(exterior i hi).1]
  exact s.shift.better.rise i

end Supply
#print axioms Supply.weave
end EFXNPlusFive.CommonHigh
