import EFXNPlusFive.CrossFirst

/-!
# Common exterior menu guards

Use only strict improvements over the actual initial prices N, not
a hypothetical improvement over the vacancy. A witness descending
from either original pair is enough, including the original row itself.
The earlier selection W is hidden from all consumers.
-/
namespace EFXNPlusFive.FreeHole
open Finset Matching PaidFour VacantMenu

variable {I G : Type*} {v : I → G → ℝ} {C : Finset G} {s r : I}
    {P Q : Finset I} {N W : I → Finset G} {f : I → G}

def FromPair (v : I → G → ℝ) (s : I) (P : Finset I) (N : I → Finset G) (i : I) : Prop :=
  ∃ q ∈ P, Quartet.Walk (edge v s N) q i

def Rise (v : I → G → ℝ) (s : I) (N : I → Finset G) (D : Finset G) : Prop :=
  ∃ i, i ≠ s ∧ value v i (N i) < value v i D

variable [DecidableEq G] [DecidableEq I] [Fintype I]

structure MenuGuard (v : I → G → ℝ) (C : Finset G) (s : I) (P : Finset I) (N : I → Finset G) :
    Prop where
  optional : ∀ q ∈ P, OptionalGuard v C s N q
  press : ∀ {k E A r}, Mobile v C k s E A → r ∈ E → (A r).card = 3 →
    (∀ i ∈ E, i ≠ r → (A i).card = 2) → (∀ i ∈ E, i ≠ r → A i ⊆ N s) → False
  quartet : ∀ {t E A}, Inventory C t E A → (∀ i, i ≠ t → Covers v C (A t) i (A i)) →
    (∃ i, FromPair v s P N i ∧ ∀ g ∈ C, v i g ≤ value v i (A t)) → False
  double : ∀ {t r E A}, Double C t r E A → (∀ i, i ≠ t → Dual v C (A t) (A r) i (A i)) →
    Switch v C t r A → FromPair v s P N r →
    (∃ D ⊆ A t, D.card = 2 ∧ Rise v s N D) → Rise v s N (A r) → False

variable [Fintype G]

theorem Start.menuGuard (a : Start v C f W s P N) (w : PaidThree v C Q W)
    (hv : ∀ i g, 0 ≤ v i g) (h8 : C.card = 8)
    (no : ¬∃ m : OwnerMap I G, IsEFX v m) (no4 : ¬∃ C' P' X, PaidFour v C' P' X) :
    MenuGuard v C s P N := by
  constructor
  · exact fun _ _ => optionalGuard_of_rank w a.rank hv h8 no no4
  · intro k E A r mob hr h3 pairs _
    have quiet : Quiet v C s := quiet_of_rank w a.rank hv h8 no no4
    exact quiet.localise (some (A r)) mob ⟨r,hr,rfl,h3,pairs⟩
  · rintro t E A b paid ⟨i,_,hi⟩
    exact no (b.complete hv a.rank.mark a.rank.top a.rank.proper a.rank.augment ⟨i,hi⟩ paid)
  · rintro t r E A b paid old _ ⟨D,hD,_,i,hi,hrise⟩ ⟨j,hj,hgt⟩
    have ht := lt_of_le_of_lt (a.choice.floor i hi)
      (lt_of_lt_of_le hrise (value_mono_of_nonnegative v hv i hD))
    have hr := lt_of_le_of_lt (a.choice.floor j hj) hgt
    obtain ⟨Z,blocked⟩ := b.blocked_of_switch hv a.rank.mark a.rank.top no paid old ⟨i,ht⟩ ⟨j,hr⟩
    exact a.clean Z _ _ blocked

#print axioms Start.menuGuard
end EFXNPlusFive.FreeHole
