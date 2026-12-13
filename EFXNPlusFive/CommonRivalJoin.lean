import EFXNPlusFive.CommonRivalReady
import EFXNPlusFive.CommonDepositChoice
import EFXNPlusFive.CommonRivalProtection

/-! The last case's exhaustive distinction is existence of an original
positive inside start, then a single comparison at p. Use the actual
maximum-priced such start, not a hypothetical extra price bound. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O A B : I → Finset G} {C : Finset G} {rank : I → ℕ}
  {h u g a b z x y w q : G} {p t m i j k : I} {σ τ : Equiv.Perm I}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem join_endings
    (none : ∀ V ρ d r l L, R0.CrossReady V ρ d r l L → R0.Protection →
      (¬ ∃ s f, Starting v O t m a u s f) → False)
    (paid : ∀ V ρ d r l L, R0.CrossReady V ρ d r l L → R0.Protection →
      ∀ s f, Starting v O t m a u s f → value v p {a,u} ≤ v p f → False)
    (dear : ∀ V ρ d r l L, R0.CrossReady V ρ d r l L → R0.Protection →
      ∀ s f, Starting v O t m a u s f →
      (∀ s' f', Starting v O t m a u s' f' → v p f' ≤ v p f) →
      v p f < value v p {a,u} → False) : False := by
  obtain ⟨V,ρ,d,r,l,L,ready⟩ := R0.cross_ready
  have prot := R0.protection
  by_cases pos : ∃ s f, Starting v O t m a u s f
  · obtain ⟨s,f,first,opt⟩ := Starting.best p pos
    by_cases sep : value v p {a,u} ≤ v p f
    · exact paid V ρ d r l L ready prot s f first sep
    exact dear V ρ d r l L ready prot s f first opt (lt_of_not_ge sep)
  exact none V ρ d r l L ready prot pos
end Rivals
#print axioms Rivals.join_endings
end EFXNPlusFive.CommonTopMenu
