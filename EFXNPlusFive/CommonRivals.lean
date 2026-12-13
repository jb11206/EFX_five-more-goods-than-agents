import EFXNPlusFive.CommonFundWalk

/-! Orient a pair of genuinely incomparable alternate terminals.
The inside request is not yet assumed to be on the arm whose g-offer
has an original complaint. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

structure Rivals (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g c e : G) (k : I)
    (a b z x y w q : G) (A B : I → Finset G) (σ τ : Equiv.Perm I) (i j : I) : Prop
    extends Deposit v C rank O p t m h u g c e k z w A σ where
  second : Deposit v C rank O p t m h u g c e k x q B τ
  arms' : O p = {a,b}
  ab : a ≠ b
  initial : Wants v O t {a,g}
  miss : ¬ Fund v C rank O p t m h u g c e k z x
  other_miss : ¬ Fund v C rank O p t m h u g c e k x z
  tt : O t = {z,x,y}
  slot : σ i = p
  other : τ j = p

theorem Fork.rivals (L : Fork v C rank O p t m h u g c e k) :
    ∃ a b z x y w q A B σ τ i j, Rivals v C rank O p t m h u g c e k a b z x y w q A B σ τ i j := by
  obtain ⟨z,x,⟨w,A,σ,D⟩,⟨q,B,τ,E⟩,miss,other⟩ := L.separated
  obtain ⟨a,b,pp,ab,want⟩ := L.arms
  have zx : z ≠ x := fun eq => miss (eq ▸ fund_refl z)
  have xt : x ∈ (O t).erase z := mem_erase.mpr ⟨zx.symm,E.zt⟩
  have sz : ((O t).erase z).card = 2 := by rw [card_erase_of_mem D.zt,L.triple]
  obtain ⟨y,_,arm⟩ := split_pair sz xt
  have tt : O t = {z,x,y} := by rw [←arm,insert_erase D.zt]
  exact ⟨a,b,z,x,y,w,q,A,B,σ,τ,σ.symm p,τ.symm p,D,E,pp,ab,want,miss,other,tt,
    σ.apply_symm_apply _,τ.apply_symm_apply _⟩

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g c e k a b z x y w q A B σ τ i j)
include R0

theorem swap : Rivals v C rank O p t m h u g c e k a b x z y q w B A τ σ j i :=
  ⟨R0.second,R0.toDeposit,R0.arms',R0.ab,R0.initial,R0.other_miss,R0.miss,
    R0.tt.trans (insert_comm _ _ _),R0.other,R0.slot⟩

theorem zx : z ≠ x := fun eq => R0.miss (eq ▸ fund_refl z)

theorem zy : z ≠ y := by
  intro eq
  have size := R0.triple
  rw [R0.tt,eq,insert_eq_of_mem (by simp)] at size
  have sub := card_insert_le x ({y} : Finset G)
  rw [card_singleton] at sub
  omega

theorem xy : x ≠ y := R0.swap.zy

theorem ap : a ∈ O p := by rw [R0.arms'];simp
theorem bp : b ∈ O p := by rw [R0.arms'];simp
theorem yt : y ∈ O t := by rw [R0.tt];simp
theorem xt : x ∈ O t := R0.second.zt
theorem xi : InX v O p t i := R0.out R0.slot
theorem xj : InX v O p t j := R0.second.out R0.other
theorem live : value v j (A j) < value v j (Alt O t g x) := by
  rw [← R0.second.pose.left R0.other]
  exact R0.poor R0.second R0.other_miss R0.other

theorem separated' : ¬ Walk (XArrow v O A p t) i j :=
  R0.isolated R0.second R0.miss R0.other_miss R0.slot R0.other

theorem forward {l : I} (path : Walk (XArrow v O B p t) j l) :
    Walk (XArrow v O A p t) j l ∧ value v l (A l) ≤ value v l (B l) :=
  ⟨R0.suffix_walk R0.second R0.other_miss R0.other path,
   R0.suffix_price R0.second R0.other_miss R0.other path⟩

theorem exit :
    ∃ l, InX v O p t l ∧ Walk (XArrow v O A p t) i l ∧
      value v l (A l) < value v l {a,z} := by
  obtain ⟨_,l,_,bid,_,path⟩ := R0.first_move R0.zt R0.arms' R0.ab R0.initial R0.pose R0.triggered
  rw [show σ.symm p = i from σ.symm_apply_eq.mpr R0.slot.symm] at path
  have toX (d) (walk : Walk (Away v O t A) i d) :
      InX v O p t d ∧ Walk (XArrow v O A p t) i d := by
    induction walk with
    | refl => exact ⟨R0.xi,.refl⟩
    | @tail l' d _ edge ih =>
      have dp : d ≠ p := by
        intro eq
        have more : value v l' (A l') < value v l' (A d) := edge.2.2
        rw [eq,R0.bare,show value v l' {w} = v l' w by simp [value]] at more
        exact (R0.current _).not_gt more
      exact ⟨⟨dp,edge.2.1⟩,ih.2.tail ⟨ih.1,⟨dp,edge.2.1⟩,edge.2.2⟩⟩
  exact ⟨l,(toX l path).1,(toX l path).2,bid⟩

theorem relay :
    ∃ l, InX v O p t l ∧ Walk (XArrow v O A p t) j l ∧
      value v l (A l) < value v l {a,x} := by
  obtain ⟨l,xl,path,bid⟩ := R0.swap.exit
  obtain ⟨new,le⟩ := R0.forward path
  exact ⟨l,xl,new,le.trans_lt bid⟩

end Rivals
#print axioms Fork.rivals
#print axioms Rivals.relay
end
end EFXNPlusFive.CommonTopMenu
