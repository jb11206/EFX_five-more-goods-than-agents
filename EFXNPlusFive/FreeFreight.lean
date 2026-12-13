import EFXNPlusFive.Core

/-! One physical packet and the exterior pure singletons off X. -/
namespace EFXNPlusFive.FreeHole
open Finset

structure Freight {I G : Type*} [DecidableEq G]
    (X : Finset I) (S D : Finset G) (R : I → Finset G) : Prop where
  owner : ∃ e ∉ X, R e = D ∧ ∀ i ∉ X, i ≠ e → ∃ g ∈ S, R i = {g}
  cover : ∀ g, g ∈ S ∪ D ↔ ∃ i ∉ X, g ∈ R i
  unique : ∀ i ∉ X, ∀ j ∉ X, ∀ g, g ∈ R i → g ∈ R j → i = j

end EFXNPlusFive.FreeHole
