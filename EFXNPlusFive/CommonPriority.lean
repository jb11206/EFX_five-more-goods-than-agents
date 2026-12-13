import EFXNPlusFive.CommonConeLow
import EFXNPlusFive.CommonTopBareReach

/-! Pareto returns with exactly one possible loser. The order is
that of the original selector, not that of a temporary assignment. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

omit [Fintype I] [Fintype G] in
theorem Patch.paid_board (s : Patch C P Q H) (nn : ∀ i g, 0 ≤ v i g)
    (U : PaidThree v C {p,t,m} O) (high : Highest v C h) (σ : Equiv.Perm I)
    (pay : ∀ i, let Y := board O p t m P Q H (σ i)
      v i h ≤ value v i Y ∧ Buys v P Q H i (value v i Y)) :
    ∃ Z, PaidThree v C Z (fun i => board O p t m P Q H (σ i)) := by
  refine ⟨_,((s.deck_new U).permute σ).paid (fun i x hx => (high.best i x hx).trans (pay i).1) ?_⟩
  intro i j
  by_cases hp : σ j = p
  · simp only [board,ite_eq_left hp];exact (pay i).2.1
  by_cases ht : σ j = t
  · simp only [board,ite_eq_right hp,ite_eq_left ht];exact (pay i).2.2.1
  by_cases hm : σ j = m
  · simp only [board,ite_eq_right hp,ite_eq_right ht,ite_eq_left hm];exact (pay i).2.2.2
  obtain ⟨x,_,hx⟩ := U.bare (σ j) (by simp [hp,ht,hm])
  simp only [board,ite_eq_right hp,ite_eq_right ht,ite_eq_right hm,hx]
  exact bare_heads ((nn i h).trans (pay i).1)

omit [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem two_turns (clr : Clear (Arrow v O)) (first : Home v O p i)
    (second : Home v O t j) (apart' : ¬ Home v O t i)
    (mi : ¬ Home v O m i) (mj : ¬ Home v O m j) :
    ∃ σ : Equiv.Perm I, σ i = p ∧ σ j = t ∧ σ m = m ∧
      ∀ d, d ≠ i → d ≠ j → σ d = d ∨ Arrow v O d (σ d) := by
  obtain ⟨α,ra⟩ := route clr first
  obtain ⟨β,rb⟩ := route clr second
  obtain ⟨bi,at',off⟩ := apart ra rb apart'
  have am : α m = m := by by_contra e;exact mi (ra.along _ e).2
  have bm : β m = m := by by_contra e;exact mj (rb.along _ e).2
  refine ⟨β.trans α,by simp [bi,ra.endslot],by simp [rb.endslot,at'],by simp [bm,am],?_⟩
  intro d di dj
  change α (β d) = d ∨ Arrow v O d (α (β d))
  by_cases eq : β d = d
  · rw [eq];exact ra.loose d di
  rw [off d eq]
  exact Or.inr ((rb.loose d dj).resolve_left eq)

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem priority {l : I} (U : PaidThree v C {s,d,l} O) (patch : Patch C P Q H)
    (old : ∀ a, Buys v P Q H a (value v a (O a)))
    (first : Home v O s i) (second : Home v O d j) (sep : ¬ Home v O d i)
    (li : ¬ Home v O l i) (lj : ¬ Home v O l j)
    (buyP : value v i (O i) < value v i P)
    (buyQ : value v j (O j) < value v j Q)
    (endpay : v l h ≤ value v l H ∧ Buys v P Q H l (value v l H)) :
    rank l < rank s ∧ rank l < rank d ∧ value v l H < value v l (O l) := by
  obtain ⟨ρ,pi,dj,ll,moved⟩ := two_turns L.trial.clear first second sep li lj
  let Y := fun a => board O s d l P Q H (ρ a)
  obtain ⟨sd,sl,dl⟩ := distinct U
  have yi : Y i = P := by simp [Y,board,pi]
  have yj : Y j = Q := by simp [Y,board,dj,sd.symm]
  have yl : Y l = H := by simp [Y,board,ll,sl.symm,dl.symm]
  have earn (a : I) (al : a ≠ l) :
      (a ≠ s ∧ a ≠ d ∧ Y a = O a) ∨ value v a (O a) < value v a (Y a) := by
    by_cases ai : a = i
    · right; rwa [ai,yi]
    by_cases aj : a = j
    · right; rwa [aj,yj]
    have np : ρ a ≠ s := fun e => ai (ρ.injective (e.trans pi.symm))
    have nd : ρ a ≠ d := fun e => aj (ρ.injective (e.trans dj.symm))
    have nl : ρ a ≠ l := fun e => al (ρ.injective (e.trans ll.symm))
    have ya : Y a = O (ρ a) := by simp [Y,board,np,nd,nl]
    rcases moved a ai aj with eq|up
    · exact Or.inl ⟨fun e => np (eq.trans e),fun e => nd (eq.trans e),by rw [ya,eq]⟩
    right; rw [ya]; exact up
  have fund : Joint v C Y := by
    apply patch.paid_board L.trial.nn U L.highest ρ
    intro a
    change v a h ≤ value v a (Y a) ∧ Buys v P Q H a (value v a (Y a))
    by_cases al : a = l
    · rwa [al,yl]
    have le : value v a (O a) ≤ value v a (Y a) := by
      rcases earn a al with ⟨_,_,eq⟩|up
      · rw [eq]
      exact up.le
    exact ⟨(L.paid.paid a _ L.highest.label).trans le,(old a).mono le⟩
  have early (a) (strict : value v a (O a) < value v a (Y a)) :
      rank l < rank a ∧ value v l H < value v l (O l) := by
    obtain ⟨b,earlier,loss⟩ := L.trial.best Y fund a strict
    change value v b (Y b) < value v b (O b) at loss
    have bl : b = l := by
      by_contra neg
      rcases earn b neg with ⟨_,_,eq⟩|up
      · rw [eq] at loss;exact lt_irrefl _ loss
      exact up.not_ge loss.le
    rw [bl,yl] at loss
    exact ⟨bl ▸ earlier,loss⟩
  have left := early s ((earn s sl).resolve_left (fun e => e.1 rfl))
  have right := early d ((earn d dl).resolve_left (fun e => e.2.1 rfl))
  exact ⟨left.1,right.1,left.2⟩

end TwoLow
#print axioms TwoLow.priority
end
end EFXNPlusFive.CommonTopMenu
