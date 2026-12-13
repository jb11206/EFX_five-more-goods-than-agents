import EFXNPlusFive.CommonPlainStart

/-! Any escape from the maximal mounted pair must be a triple
served by that pair's own physical slot. It leads to a second
triple whose every head is already guarded at the new prices. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

structure PlainShift (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (h : G) (L : (I → Finset G) → Prop)
    (P Q : Finset G) (A : I → Finset G) (σ : Equiv.Perm I)
    (K : Finset G) (x : G) (B : I → Finset G) (τ : Equiv.Perm I) : Prop where
  chosen : PlainPair v C O p t m L P Q A σ
  src : OuterSource v O t A (σ.symm p)
  step : Slide v O t A B (σ.symm p) K
  pose : Pose v O p t m K (O m) B τ
  keep : L B
  before : Early.Guarded v A K
  claim : ∃ k, ¬ Home v O t k ∧ value v k (A k) < value v k K
  remain : Q = insert x K
  xk : x ∉ K
  xp : x ∉ P
  triple : K.card = 3
  after : Early.Guarded v B (insert x P)
  low : ∀ k, Home v O t k → value v k K < v k h ∧ value v k (insert x P) < v k h

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem pair_plain_cases (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (stable : Preserved v C O p t m L) (d : PlainPair v C O p t m L P Q A σ) :
    (Early.Guarded v A Q ∧ ∀ k, Home v O t k → value v k P < v k h ∧ value v k Q < v k h) ∨
      ∃ K x B τ, PlainShift v C O p t m h L P Q A σ K x B τ := by
  let base := s.inside_setup hm
  have cap := base.guard_pair d.parts.swap.core_middle d.pair d.pose.rise
  have orig : Early.Guarded v O P := pair_guard d.parts.swap.core_middle d.pair s.paid.paid
  rcases s.active_only hm bad d.pose d.parts d.pair.ge cap (.inl orig) with stop|move
  · left
    obtain ⟨j,_,bid⟩ := d.seed
    have high := (base.cap j).trans bid
    exact ⟨stop,base.full_low d.pose d.parts cap stop
      ⟨j,high,Heads.raise (base.pair_heads_at d.parts.swap.core_middle d.pair j) high⟩ (.inl orig)⟩
  right
  obtain ⟨K,k,r,B,sub,kc,guard,out,want,src,act,slot⟩ := move
  have four : Q.card = 4 := by
    have size := parts_size d.parts
    rw [d.pair,base.two,base.eight] at size
    omega
  have kt : K.card = 3 := by
    have lt := card_lt_card sub
    by_contra ne
    exact d.block s.trial.nn stable d.pose d.parts d.pair.ge d.keep (fun _ => le_rfl)
      slot act sub.le (by omega)
  obtain ⟨x,xq,stock⟩ := base.choose_stock d.parts d.pair.ge sub kc
  have rem : Q = insert x K := by
    refine (eq_of_subset_of_card_le (insert_subset xq sub.le) ?_).symm
    rw [card_insert_of_notMem stock.middle,kt,four]
  have parts := d.parts.complement rem stock.middle
  have prior := base.prior d.pose stock d.pair guard
  obtain ⟨τ,post⟩ := d.pose.shift_left slot act
  have rise := act.better.rise
  have payK : Early.Guarded v B K := fun j => Heads.raise (guard j) (rise j)
  have kept := stable d.pose d.parts d.pair.ge d.keep slot act
  have payN : Early.Guarded v B (insert x P) := by
    rcases s.active_only hm bad post parts kc payK (.inr ⟨A,prior⟩) with ok|move'
    · exact ok
    obtain ⟨J,_,l,W,subJ,jc,_,_,_,_,slide,slot'⟩ := move'
    have size := card_lt_card subJ
    rw [card_insert_of_notMem stock.left,d.pair] at size
    exact (d.block s.trial.nn stable post parts kc kept rise slot' slide subJ.le (by omega)).elim
  have floor : value v r (A r) ≤ value v r (insert x P) := by
    rw [d.pose.left slot]
    exact mono_value s.trial.nn r (subset_insert _ _)
  have low := base.full_low post parts payK payN
    ⟨r,((base.cap r).trans (d.pose.rise r)).trans floor,Heads.raise (guard r) floor⟩ (.inr ⟨A,prior⟩)
  have eq : σ.symm p = r := σ.symm_apply_eq.mpr slot.symm
  exact ⟨K,x,B,τ,d,eq.symm ▸ src,eq.symm ▸ act,post,kept,guard,⟨k,out,want⟩,
    rem,stock.middle,stock.left,kt,payN,low⟩

/-- No private sponsor is needed for the two simultaneous low prices on
the old home cone. This version works from any correctly mounted pair. -/
theorem pair_plain_low (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (pose : Pose v O p t m P (O m) A σ) (parts : Parts C P Q (O m))
    (pc : P.card = 2)
    (seed : ∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j Q) :
    ∃ U V, Parts C U V (O m) ∧
      ∀ k, Home v O t k → value v k U < v k h ∧ value v k V < v k h := by
  obtain ⟨D,N,B,τ,d⟩ := plain_choose (fun _ => True) pose parts pc seed trivial
  have stable : Preserved v C O p t m (fun _ => True) := by unfold Preserved; intros; trivial
  rcases s.pair_plain_cases hm bad stable d with stop|⟨K,x,W,ρ,move⟩
  · exact ⟨D,N,d.parts,stop.2⟩
  exact ⟨K,insert x D,d.parts.complement move.remain move.xk,move.low⟩

end TwoLow
end EFXNPlusFive.CommonTopMenu
