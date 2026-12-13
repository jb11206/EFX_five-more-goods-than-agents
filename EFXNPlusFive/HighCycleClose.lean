import EFXNPlusFive.HighCycleArena
import EFXNPlusFive.SingleClose

/-! Uniform terminal for all three paired origins high. No assumption
about whole-market extremality, tie breaking outside the given generic
prices, or the number of offered arms is an input. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j : I} {B : I → Finset G}
  {h c d : G} {p : I → ℕ}

theorem high_cycle_from_arena
    (finish : ∀ i k j u b x y f z, Single.Arena v C ρ B h c d p i k j u b x y f z → False)
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p) (pr : Priority v C h p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (gen : ∀ i, Function.Injective (value v i))
    (tri : Cycle v ρ B c d i k j) (ik : i ≠ k) (ij : i ≠ j) (kj : k ≠ j)
    (hi : Top v C i h) (hk : Top v C k h) (hj : Top v C j h) : False := by
  have cyc : CycleFrame v C h ρ B c d p i k j :=
    ⟨s,o,pr,nn,no,hc,tri,ik,ij,kj⟩
  obtain ⟨i',k',j',u,b,x,y,f,z,arena⟩ := Broad.high_arena cyc gen hi hk hj
  exact finish i' k' j' u b x y f z arena

theorem high_cycle_close
    (s : Deck v C h ρ B c d) (o : Optimal v C h ρ B p) (pr : Priority v C h p)
    (nn : ∀ i g, 0 ≤ v i g) (no : ¬∃ A : OwnerMap I G, IsEFX v A) (hc : C.card = 9)
    (gen : ∀ i, Function.Injective (value v i))
    (tri : Cycle v ρ B c d i k j) (ik : i ≠ k) (ij : i ≠ j) (kj : k ≠ j)
    (hi : Top v C i h) (hk : Top v C k h) (hj : Top v C j h) : False :=
  high_cycle_from_arena (fun _ _ _ _ _ _ _ _ _ arena => arena.impossible)
    s o pr nn no hc gen tri ik ij kj hi hk hj

end EFXNPlusFive.Homogeneous.ProtectedStop
