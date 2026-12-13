import EFXNPlusFive.BroadTMenu

/-! The other three exceptional menus. The price at a restored
second chooser is never assumed to be an incumbent price. -/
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




namespace Sheet
variable (s : Sheet v C h ρ B c d p i k j u b x y f z)
include s

variable (mkt : Board v ρ B i k j U)
include mkt

theorem banSP (view : Shown (rows ρ i) (pairBook B k j {x,b,z} {u,d}) U)
    (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) : False := by
  have via := s.via_N (view.sold mkt.paid)
  have dsk := s.desk mkt view (s.billS up fk).covered s.coverP s.yf s.yc s.fc
    s.yC s.fC s.deck.pc s.yh s.fh s.deck.ch (standard mkt s.swap.safeF)
    (standard mkt (not_bid (s.S_forbid_k up fk via))) (s.testSPK mkt view up fk) (by
      intro g
      rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
        mark_three s.bx.symm s.xz s.bz,mark_three s.yf s.yc s.fc]
      omega)
  apply dsk.choose
  · exact fun cs ct => dsk.take cs ct (s.upgrade (s.purchase up fk) (pair_BC _ _ _))
  · intro cr ct
    exact dsk.swap.take_pick cr ct (s.promote (fk.via s.clear s.onlyK) (pair_BC _ _ _)) via
      (fun _ _ pf => s.j_buys_P ((in_packet s.nn j (by simp)).trans pf))

theorem banSK (view : Shown (rows ρ i) (pairBook B k j {x,b,z} {f,c}) U)
    (up : Bid v ρ B {u,d}) (fk : Bid v ρ B {f,c}) : False := by
  have via := s.via_S (view.sold mkt.paid)
  have dsk := s.desk mkt view (s.billS up fk).covered s.coverK s.uy s.ud s.yd
    s.uC s.yC s.deck.pd s.uh s.yh s.deck.flip.ch (standard mkt (not_bid (s.noB up fk via)))
    (s.testSKP mkt view up fk) (standard mkt (not_bid (s.S_forbid_j up fk via))) (by
      intro g
      rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.fc,
        mark_three s.bx.symm s.xz s.bz,mark_three s.uy s.ud s.yd]
      omega)
  apply dsk.choose_two (fun _ _ qt => s.i_buys_K ((in_packet s.nn _ (by simp)).trans qt))
  exact fun cs ct => dsk.take cs ct
    (s.upgrade (flip_pair s.kd s.jd s.kj (s.purchase up fk)) (pair_AC _ _ _))

theorem banUP (view : Shown (rows ρ i) (pairBook B k j {x,y,z} {u,d}) U)
    (alt : Bid v ρ B {f,c} ∨ Bid v ρ B {b,c}) : False := by
  obtain ⟨bid,up,_⟩ := s.two_info (view.sold mkt.paid) s.novelU s.novelP
  have via := bid.via s.clear s.onlyU
  have dsk := s.desk mkt view s.billU.covered s.coverP s.bf s.bc s.fc
    s.bC s.fC s.deck.pc s.bh s.fh s.deck.ch (standard mkt s.safeBF)
    (s.testUPP mkt view up) (s.testUPK mkt view up) (by
      intro g
      rw [s.Xi,s.Xk,s.Xj,mark_two s.ub,mark_two s.xy,mark_two s.fz,mark_two s.ud,
        mark_three s.xy s.xz s.yz,mark_three s.bf s.bc s.fc]
      omega)
  rcases alt with fk|bp
  · apply dsk.choose
    · exact fun cs ct => dsk.take cs ct (s.upgrade (s.purchase up fk) (pair_BC _ _ _))
    · intro cr ct
      exact dsk.swap.take_pick cr ct (s.promote (fk.via s.clear s.onlyK) (pair_BC _ _ _)) via
        (fun _ _ pf => s.j_buys_P ((in_packet s.nn j (by simp)).trans pf))
  · apply dsk.swap.choose_two
      (fun _ pu pb => s.i_double up bp ((in_packet s.nn i (by simp)).trans pu)
        ((in_packet s.nn i (by simp)).trans pb))
    intro cr ct
    have jB := bp.via s.clear (s.pivot (s.b_offered bp)).flip.onlyP
    have sale := s.pair_play via jB (Or.inl (s.onlyU.ban s.srcJ s.kj.symm))
    exact dsk.swap.take cr ct (s.upgrade (flip_pair s.kd s.jd s.kj sale) (pair_AC _ _ _))


end Sheet
end EFXNPlusFive.Homogeneous.Broad
