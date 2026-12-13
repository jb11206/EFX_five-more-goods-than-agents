import EFXNPlusFive.SingleClose

/-! The low paired root in a live cycle yields the actual guarded market.
Nothing about the prices at the remaining singleton rows is assumed except
the original paid and subset-generic hypotheses. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet Single

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {v : I → G → ℝ} {C : Finset G} {ρ i k j : I} {B : I → Finset G}
    {h c d u b x y f z : G} {p : I → ℕ}

theorem low_bank_close (dck : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (gen : ∀ i, Function.Injective (value v i)) (tri : Cycle v ρ B c d k j i)
    (kj : k ≠ j) (ki : k ≠ i) (ji : j ≠ i)
    (low : LowTriangleBank v C ρ B h c d k j i x y f z u b) : False := by
  have s := Frame.of_low dck o pr nn no hc gen tri kj ki ji low
  exact (s.arena (s.guard low.backwardNeed).le (Or.inr low.backwardNeed)).impossible

theorem low_cycle_close (dck : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (pr : Priority v C h p) (nn : ∀ i g, 0 ≤ v i g)
    (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (gen : ∀ i, Function.Injective (value v i)) (tri : Cycle v ρ B c d i k j)
    (ik : i ≠ k) (ij : i ≠ j) (kj : k ≠ j)
    (low : ¬Top v C i h) : False := by
  obtain ⟨_,_,_,_,_,_,bank⟩ := low_triangle_bank dck o pr nn no hc gen tri ik ij kj low
  exact low_bank_close dck o pr nn no hc gen tri ik ij kj bank

theorem distinct_cycle (dck : Deck v C h ρ B c d) (o : Optimal v C h ρ B p)
    (tri : Cycle v ρ B c d i k j) : i ≠ k ∧ i ≠ j ∧ k ≠ j := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl; exact no_mixed_self dck o _ (tri false).1
  · rintro rfl; exact no_mixed_self dck o _ (tri false).2.2
  rintro rfl; exact no_mixed_self dck o _ (tri false).2.1

#print axioms low_cycle_close
#print axioms distinct_cycle
end EFXNPlusFive.Homogeneous.ProtectedStop
