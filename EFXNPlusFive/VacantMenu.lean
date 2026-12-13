import EFXNPlusFive.Core

/-!
# A full physical menu with one unmatched packet

The packet indexed by s is *not* yet assigned. Its witness need not be s.
All other packets are held by their own indices and already afford the
active atoms and every one-deletion head of the missing packet.
-/

namespace EFXNPlusFive
variable {I G : Type*} [DecidableEq G]

structure VacantMenu (v : I → G → ℝ) (C : Finset G) (s : I)
    (B : I → Finset G) : Prop where
  cover : ∀ g, ∃ i, g ∈ B i
  unique : ∀ i j g, g ∈ B i → g ∈ B j → i = j
  ordinary : ∀ i, i ≠ s → ((B i).card = 2 ∧ B i ⊆ C) ∨ ∃ g, g ∉ C ∧ B i = {g}
  missing : ((B s).card = 3 ∧ B s ⊆ C) ∨ (B s).card = 2
  paid : ∀ i, i ≠ s → ∀ g ∈ C, v i g ≤ value v i (B i)
  heads : ∀ i, i ≠ s → ∀ g ∈ B s, value v i ((B s).erase g) ≤ value v i (B i)
  witness : ∃ i, ∀ g ∈ C, v i g ≤ value v i (B s)

end EFXNPlusFive
