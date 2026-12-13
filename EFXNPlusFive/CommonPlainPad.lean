import EFXNPlusFive.CommonPlainHandback
import EFXNPlusFive.CommonPlainInlet

/-! The three residual free atoms of a pair, or the two residual
free atoms of a triple, give the same literal pad ledger. -/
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

theorem plain_pad (hm : Home v O t m) (parts : Parts C P Q (O m))
    (small : 2 ≤ P.card) (large : P.card ≤ 3) (cq : c ∈ Q) (fq : f ∈ Q) (fc : f ≠ c) :
    ∃ x, Stock C P {c,u} {h,f} x := by
  let base := s.inside_setup hm
  have pa : Parts C P Q {h,u} := by rw [← s.topPair];exact parts
  have qc := parts_size parts
  rw [base.two,base.eight] at qc
  have rem : 0 < ((Q.erase c).erase f).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨fc,fq⟩),card_erase_of_mem cq]
    omega
  obtain ⟨x,xf⟩ := card_pos.mp rem
  obtain ⟨diff,xc⟩ := mem_erase.mp xf
  obtain ⟨ne,xq⟩ := mem_erase.mp xc
  have clear (y : G) (hy : y ∈ Q) : y ≠ h ∧ y ≠ u := by simpa using pa.th y hy
  have cu := (clear c cq).2
  have hf := (clear f fq).1.symm
  have subC : ({c,u} : Finset G) ⊆ C :=
    insert_subset (pa.core_middle cq) (singleton_subset_iff.mpr (pa.core_right (by simp)))
  have subH : ({h,f} : Finset G) ⊆ C :=
    insert_subset s.highest.label (singleton_subset_iff.mpr (pa.core_middle fq))
  have both (y : G) (hy : y ∈ P) : y ∉ ({c,u} : Finset G) ∧ y ∉ ({h,f} : Finset G) := by
    have hand := pa.ph y hy
    have nc : y ≠ c := fun e => pa.pt y hy (e.symm ▸ cq)
    have nf : y ≠ f := fun e => pa.pt y hy (e.symm ▸ fq)
    simp only [mem_insert,mem_singleton] at hand ⊢
    tauto
  have split : Patch C P {c,u} {h,f} := by
    refine ⟨⟨small,parts.swap.core_middle⟩,⟨(card_pair cu).ge,subC⟩,
      ⟨(card_pair hf).ge,subH⟩,fun y hy => (both y hy).1,fun y hy => (both y hy).2,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|mem
    · simp [(clear y cq).1,fc.symm]
    rw [mem_singleton.mp mem]
    simp [s.hu.symm,(clear f fq).2.symm]
  have nx : x ∉ P := fun mem => pa.pt x mem xq
  have xu := (clear x xq).2
  have xh := (clear x xq).1
  refine ⟨x,split,parts.core_middle xq,nx,by simp [ne,xu],by simp [xh,diff],?_⟩
  by_cases pair : P.card = 2
  · exact Or.inl ⟨pair,card_pair cu,card_pair hf⟩
  right
  have actual : Q = {x,c,f} := by
    refine (eq_of_subset_of_card_le (by simp [insert_subset,xq,cq,fq] : ({x,c,f} : Finset G) ⊆ Q) ?_).symm
    rw [card_insert_of_notMem (by simp [ne,diff] : x ∉ ({c,f} : Finset G)),card_pair fc.symm]
    omega
  refine ⟨?_,?_,split.ph,?_⟩
  · intro y
    rw [pa.cover,actual]
    simp only [mem_insert,mem_singleton]
    tauto
  · intro y hy mem
    exact (mem_insert.mp mem).elim (fun e => nx (e ▸ hy)) (split.pt y hy)
  intro y hy
  rcases mem_insert.mp hy with rfl|hold
  · simp [xh,diff]
  exact split.th y hold

end TwoLow

theorem plain_ledger (paid : PaidThree v C {p,t,m} O)
    (stock : Stock C P K D x) (zc : z ∉ C)
    (bare : board O p t m P K D r = {z}) :
    Ledger (insert z C) (Function.update (board O p t m P K D) r {z,x}) := by
  let Z := board O p t m P K D
  have base : Deck C {p,t,m} Z := stock.patch.deck_new paid
  obtain ⟨pt,pm,tm⟩ := distinct paid
  have missing (j : I) (hj : j ∈ ({p,t,m} : Finset I)) : x ∉ Z j := by
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · simpa [Z,board] using stock.left
    · simpa [Z,board,pt.symm] using stock.middle
    simpa [Z,board,pm.symm,tm.symm] using stock.right
  have fresh (j : I) : x ∉ Z j :=
    fun hx => missing _ ((base.where_active _ hx).mp stock.xc) hx
  apply ledger_of_pad base fresh stock.xc zc bare
  rcases stock.final with ⟨pc,kc,dc⟩|parts
  · left
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · simpa [Z,board] using pc
    · simpa [Z,board,pt.symm] using kc
    simpa [Z,board,pm.symm,tm.symm] using dc
  right
  intro y yx
  obtain ⟨j,hy⟩ := (board_real paid parts).1 y
  refine ⟨j,?_⟩
  by_cases jt : j = t
  · subst j
    simp only [board,ite_eq_right pt.symm,ite_true,mem_insert] at hy
    simpa [Z,board,pt.symm] using hy.resolve_left yx
  simpa [Z,board,jt] using hy

end EFXNPlusFive.CommonTopMenu
