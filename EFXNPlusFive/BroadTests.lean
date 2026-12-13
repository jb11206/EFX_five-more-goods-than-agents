import EFXNPlusFive.BroadBids

/-! Clearing prices of the seven symmetric physical patterns. A
tested move is required to have a real buyer only when a strict
improvement would actually bring that move into play. -/
namespace EFXNPlusFive.Homogeneous.Broad
open Finset Quartet Exchange Single
open ProtectedStop (PairSource Sole CycleFrame Cycle PhysicalOffer Offered BroadFrame
  source_only three_charged_rows high_cone named_pair walk_away)

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t w a n : I} {B : I → Finset G}
  {h c d u b x y f z l m q : G} {p : I → ℕ} {T R P Q Y : Finset G}
  {D L : Finset I} {F H : I → ℝ} {U V A : I → Finset G} {S Z : Finset G}
  {σ : Equiv.Perm I} {α β : ℝ}


def Bills (v : I → G → ℝ) (ρ i : I) (U : I → Finset G) (T : Finset G) :=
  ∀ a ∈ rows ρ i, value v a T ≤ value v a (U a)

theorem standard (m : Board v ρ B i k j U) (pay : SeatsPay v ρ B T) :
    Bills v ρ i U T :=
  fun a ad => (pay a (mem_rows.mp ad).1).trans (m.paid a ad)

theorem probe (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j R S) U)
    (moves : Bid v ρ B T → Admit v ρ B i k j R S ∧ Admit v ρ B i k j T S ∧
      Admit v ρ B i k j R T ∧ Blocked v (rows ρ i) B k j R S T) :
    Bills v ρ i U T := by
  by_cases bid : Bid v ρ B T
  · obtain ⟨a,b,c,d⟩ := moves bid
    exact m.test view a b c d
  exact standard m (not_bid bid)


namespace Sheet
variable (s : Sheet v C h ρ B c d p i k j u b x y f z)
include s


theorem testKPT (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {f,c} {u,d}) U)
    (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Bills v ρ i U {x,y,b} := by
  apply probe m view
  intro _
  exact ⟨s.allowKP,s.allowTP,(s.reverse (s.allowTK (Or.inl up))),
    (s.turn (s.blockTKP up fk))⟩

theorem testKPU (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {f,c} {u,d}) U)
    (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Bills v ρ i U {x,y,z} := by
  apply probe m view
  intro _
  exact ⟨s.allowKP,(s.allowUP (Or.inl fk)),(s.reverse s.allowUK),
    (s.turn (s.blockUKP up fk))⟩

theorem testKPS (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {f,c} {u,d}) U)
    (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Bills v ρ i U {x,b,z} := by
  apply probe m view
  intro _
  exact ⟨s.allowKP,(s.allowSP up fk),(s.reverse (s.allowSK up fk)),
    (s.turn (s.blockSKP up fk))⟩

theorem testTPK (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {x,y,b} {u,d}) U)
    (up : Bid v ρ B {u,d}) :
    Bills v ρ i U {f,c} := by
  apply probe m view
  intro bid
  exact ⟨s.allowTP,s.allowKP,(s.allowTK (Or.inl up)),
    (s.back (s.blockTKP up bid))⟩

theorem testTKP (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {x,y,b} {f,c}) U)
    (fk : Bid v ρ B {f,c}) :
    Bills v ρ i U {u,d} := by
  apply probe m view
  intro bid
  exact ⟨(s.allowTK (Or.inl bid)),(s.reverse s.allowKP),s.allowTP,
    (s.blockTKP bid fk)⟩

theorem testTKK (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {x,y,b} {f,c}) U)
    (fk : Bid v ρ B {f,c}) :
    Bills v ρ i U {z,d} := by
  apply probe m view
  intro bid
  exact ⟨(s.allowTK (Or.inr bid)),s.allowKK,(s.other.flip.allowTK (Or.inr fk)),
    s.blockTKK⟩

theorem testTKJ (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {x,y,b} {f,c}) U)
    (alt : Bid v ρ B {u,d} ∨ Bid v ρ B {z,d}) :
    Bills v ρ i U {u,z} := by
  have via := s.via_J (view.sold m.paid)
  apply probe m view
  intro _
  exact ⟨(s.allowTK alt),(s.allowJK via),(s.allowTJ via),
    (s.blockTKJ via)⟩

theorem testUPK (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {x,y,z} {u,d}) U)
    (up : Bid v ρ B {u,d}) :
    Bills v ρ i U {f,c} := by
  apply probe m view
  intro bid
  exact ⟨(s.allowUP (Or.inl bid)),s.allowKP,s.allowUK,
    (s.back (s.blockUKP up bid))⟩

theorem testUPP (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {x,y,z} {u,d}) U)
    (up : Bid v ρ B {u,d}) :
    Bills v ρ i U {b,c} := by
  apply probe m view
  intro bid
  exact ⟨(s.allowUP (Or.inr bid)),(s.allowPP (s.b_offered bid)),((s.pivot (s.b_offered bid)).flip.allowUP (Or.inr up)),
    s.blockUPP⟩

theorem testSPK (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {x,b,z} {u,d}) U)
    (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Bills v ρ i U {f,c} := by
  apply probe m view
  intro _
  exact ⟨(s.allowSP up fk),s.allowKP,(s.allowSK up fk),
    (s.back (s.blockSKP up fk))⟩

theorem testSKP (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {x,b,z} {f,c}) U)
    (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) :
    Bills v ρ i U {u,d} := by
  apply probe m view
  intro _
  exact ⟨(s.allowSK up fk),(s.reverse s.allowKP),(s.allowSP up fk),
    (s.blockSKP up fk)⟩

theorem testTJK (m : Board v ρ B i k j U)
    (view : Shown (rows ρ i) (pairBook B k j {x,y,b} {u,z}) U)
    (up : Bid v ρ B {u,d}) (via : Via v ρ B j {x,y,b}) :
    Bills v ρ i U {f,c} := by
  apply probe m view
  intro _
  exact ⟨(s.allowTJ via),(s.reverse (s.allowJK via)),(s.allowTK (Or.inl up)),
    (s.back (s.blockTKJ via))⟩

theorem J_needs_P (bid : Bid v ρ B {u,z}) : Bid v ρ B {u,d} := by
  by_contra no
  obtain ⟨a,an,gain⟩ := bid
  exact (not_lt_of_ge (s.safeUZ (s.u_else no) _ an)) gain


end Sheet
end EFXNPlusFive.Homogeneous.Broad
