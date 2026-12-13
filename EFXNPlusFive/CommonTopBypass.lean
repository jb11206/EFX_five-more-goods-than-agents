import EFXNPlusFive.CommonTopCargo

/-! An improvement that hides an earlier demand only affects buyers
originally reachable from the releasing source. The proof uses the
actual cyclic-cleaning permutation, not an implicit path assumption. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B N : I → Finset G} {Q J Y : Finset G} {q y w c d l : G} {s : I}

namespace Pose
variable (D : Pose v O p t m P H A σ)
include D

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem injective_off (U : PaidThree v C {p,t,m} O) (patch : Patch C P J H)
    (it : i ≠ t) (jt : j ≠ t) (eq : A i = A j) : i = j := by
  obtain ⟨R,K⟩ := D.pile U patch
  obtain ⟨x,hx⟩ := K.assigned i
  apply K.unique _ _ x hx
  rwa [Function.update_of_ne jt,← eq,← Function.update_of_ne it J A]

omit [Fintype G] [DecidableEq G] in
/-- Any changed seat lies on an old strict path from s. The only
apparent exception would be a disjoint cycle; old settledness bars
one even when equalities are allowed at the prices. -/
theorem provenance (U : PaidThree v C {p,t,m} O) (patch : Patch C P J H)
    (act : Slide v O t A B s J) (moved : B k ≠ A k) :
    Walk (Away v O t A) s k := by
  classical
  obtain ⟨τ,pin,move⟩ := act.route
  have outside (i) (h' : τ i ≠ i) : ¬ Home v O t i := fun hi => h' (pin i hi)
  by_contra no
  let V := univ.filter fun i => τ i ≠ i ∧ ¬ Walk (Away v O t A) s i
  have mk : τ k ≠ k := by
    intro eq
    have ks : k ≠ s := fun same => no (same ▸ (.refl : Walk (Away v O t A) s s))
    exact moved (by simp [move,eq,ks])
  obtain ⟨i,hi,first⟩ := D.clear V ⟨k,mem_filter.mpr ⟨mem_univ _,mk,no⟩⟩
  obtain ⟨mi,nsi⟩ := (mem_filter.mp hi).2
  have is' : i ≠ s := fun e => nsi (e ▸ (.refl : Walk (Away v O t A) s s))
  let j := τ.symm i
  have ji : τ j = i := τ.apply_symm_apply i
  have mj : τ j ≠ j := fun eq => mi ((congrArg τ (ji.symm.trans eq)).trans ji)
  have iout := outside _ mi
  have jout := outside _ mj
  have actual : B j = A i := by rw [move,Function.comp_apply,ji,Function.update_of_ne is']
  have neq : B j ≠ A j := by
    rw [actual]
    intro eq
    have ij := D.injective_off U patch
      (show i ≠ t from fun e => iout (e ▸ (.refl : Home v O t t)))
      (show j ≠ t from fun e => jout (e ▸ (.refl : Home v O t t))) eq
    exact mj (ji.trans ij)
  have strict := (act.better j).resolve_left neq
  rw [actual] at strict
  have edge : Away v O t A j i := ⟨jout,iout,strict⟩
  exact first j (mem_filter.mpr ⟨mem_univ _,mj,fun sj => nsi (sj.tail edge)⟩) edge

omit [Fintype G] [DecidableEq G] in
theorem bypass (U : PaidThree v C {p,t,m} O) (patch : Patch C P J H)
    (act : Slide v O t A B s J) (bad : ¬ Whole v A Y) (now : Whole v B Y) :
    ∃ N, Slide v O t A N s Y := by
  unfold Whole at bad
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  have moved : B i ≠ A i := by
    intro eq
    have pay := now i
    rw [eq] at pay
    exact pay.not_gt hi
  have path := D.provenance U patch act moved
  exact give D.clear path (away_forward act.source path) hi

end Pose

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

/-- The honest-packet version of the bypass. If a freshly paid
anchor pairing has no strict buyer left, there is a direct earlier
slide from that very first source to the pairing. -/
theorem skip (D : Pose v O p t m {a,y} H A σ)
    (S : Parts C {a,y} (insert c J) H) (fresh : c ∉ J)
    (ay : a ≠ y) (hh : H.card = 2) (jc : 2 ≤ J.card)
    (src : OuterSource v O t A s) (left : σ s = p) (act : Slide v O t A B s J)
    (home : HomeGuard v O t {a,y}) (ask : Early.Guarded v A J)
    (yc : Whole v A {y,c}) (now : Whole v B {a,c})
    (high : v t h ≤ max (value v t (insert c {a,y})) (value v t J)) :
    ∃ N, Slide v O t A N s {a,c} := by
  have bad : ¬ Whole v A {a,c} := by
    intro ac
    have paid := Whole.pad L.trial.nn ay (home.source D.home src (D.left left)) ac yc
    exact L.pad_menu D S fresh hh left act paid ask high
  exact D.bypass L.paid (S.into (card_pair ay).ge jc hh.ge (subset_insert _ _)) act bad now

end TwoLow

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem joint_menu_high (nn : ∀ i g, 0 ≤ v i g)
    (cp : c ∉ P) (cd : c ≠ d) (dj : d ∈ J)
    (price : v t h + v t h ≤ value v t P + value v t {c,d}) :
    v t h ≤ max (value v t (insert c P)) (value v t J) := by
  rw [pair_price v t cd,add_left_comm (value v t P),← add_assoc] at price
  have first : value v t (insert c P) = v t c + value v t P := by
    simp only [value,sum_insert cp]
  rw [← first] at price
  apply le_of_not_gt
  intro low
  obtain ⟨p,j⟩ := max_lt_iff.mp low
  exact price.not_gt (add_lt_add p ((atom_le nn t dj).trans_lt j))

#print axioms Pose.provenance
#print axioms TwoLow.skip

end
end EFXNPlusFive.CommonTopMenu
