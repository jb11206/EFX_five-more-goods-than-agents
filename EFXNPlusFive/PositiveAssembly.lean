import EFXNPlusFive.PositiveFrontier

/-!
# Conditional assembly of the literal endpoint

The three terminal dischargers below are ordinary quantified propositions:
none is added to the environment as an axiom. Their actual proofs are
required to specialise the final implication. All nonempty finite input
types, zeros, ties and physical-deletion tests are covered by the outer
strict-comparison transfer.
-/
namespace EFXNPlusFive.PositiveFrontier
open Finset CommonTopMenu

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C : Finset G}

structure Conditions (v : I → G → ℝ) (C : Finset G) : Prop where
  nonempty : Nonempty I
  excess : Fintype.card G = Fintype.card I + 5
  positive : ∀ i g, 0 < v i g
  generic : ∀ i, Function.Injective (value v i)
  no : ¬∃ a : OwnerMap I G, IsEFX v a
  no4 : ¬∃ D P X, PaidFour v D P X
  eight : C.card = 8

omit [DecidableEq I] in
theorem Conditions.nn (c : Conditions v C) : ∀ i g, 0 ≤ v i g :=
  fun i g => (c.positive i g).le

def CommonTarget (I G : Type*) [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] :=
  ∀ {v : I → G → ℝ} {C : Finset G}, Conditions v C →
    ∀ {rank : I → ℕ} {O : I → Finset G} {p t m : I} {h u g : G},
      TwoLow v C rank O p t m h u g → False

def RestrictedTarget (I G : Type*) [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] :=
  ∀ {v : I → G → ℝ} {C : Finset G}, Conditions v C →
    ∀ {f : I → G} {A : Finset I} {h : G} {P : Finset I} {W : I → Finset G}
      {t : I} {Q : Finset I} {X : I → Finset G},
      OneSide.SideStart v C f A h P W t Q X → False

def OrdinaryTarget (I G : Type*) [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] :=
  ∀ {v : I → G → ℝ} {C : Finset G}, Conditions v C →
    ∀ {f : I → G} {Q : Finset I} {X : I → Finset G} {s : I}
      {P : Finset I} {A : I → Finset G},
      PaidThree v C Q X → s ∈ Q → FreeHole.Start v C f X s P A → False

theorem of_dischargers (common : CommonTarget I G)
    (restricted : RestrictedTarget I G) (ordinary : OrdinaryTarget I G) :
    ExactStatement I G := by
  apply exactStatement_of_positive_generic
  intro nonempty hex v pos gen
  by_contra no
  obtain ⟨C,eight,residual⟩ := frontier pos hex gen no
  have c : Conditions v C := ⟨nonempty,hex,pos,gen,no,no_four pos hex gen no,eight⟩
  rcases residual with ⟨h,_,select⟩ | ⟨f,A,h,P,W,⟨t,other⟩,choose⟩ | ⟨f,Q,X,paid,s,inside,P,A,start⟩
  · have inj := Fin.val_injective.comp (Fintype.equivFin I).injective
    obtain ⟨O,p,t,m,u,g,two⟩ := select _ inj
    exact common c two
  · obtain ⟨Q,X,start⟩ := choose t other
    exact restricted c start
  exact ordinary c paid inside start

#print axioms of_dischargers
end EFXNPlusFive.PositiveFrontier
