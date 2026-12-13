import EFXNPlusFive.HomogeneousBridge
import EFXNPlusFive.ProtectedClose

/-!
# A paid four-pair start leaves only the simultaneous two-colour cycle

The homogeneous cut, initial reserve, priority, and optimal allocation
are all constructed here. The possible cycle is on the actual packets
of that allocation, not an input to this theorem.
-/
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace EFXNPlusFive.Homogeneous
open Finset PaidFour Quartet ProtectedStop
open scoped BigOperators
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {P D : Finset I} {B : I → Finset G}
  {h c d x y : G} {ρ i j r t : I} {p : I → ℕ}


variable {a b u : I} {q : G} {R T : Finset G}


variable {l m n f g : G} {w : I}


variable {M : Finset I} {A U : I → Finset G} {e k : G} {p' : I → ℕ}


theorem paid_four_or_live_cycle (s : PaidFour v C P B)
    (nn : ∀ i g, 0 ≤ v i g) (hex : Fintype.card G = Fintype.card I + 5)
    (gen : ∀ i, Function.Injective (value v i)) :
    (∃ alloc : OwnerMap I G, IsEFX v alloc) ∨
    ∃ D h ρ, Cut v C D h ∧ LiveCycle v C h ρ := by
  rcases paid_four_or_cut_reserve s nn hex with done | ⟨D,h,cut,ρ,P,B,r⟩
  · exact Or.inl done
  obtain ⟨c,d,dck⟩ := r.deck (s.card_active hex)
  rcases deck_or_live_cycle dck cut nn (s.card_active hex) gen with done | cyc
  · exact Or.inl done
  · exact Or.inr ⟨D,h,ρ,cut,cyc⟩

end
#print axioms paid_four_or_live_cycle
end EFXNPlusFive.Homogeneous
