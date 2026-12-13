import EFXNPlusFive.BroadQuartet

/-! Every all-high cycle now gives a single-market arena. The two
or three broad roots alternative is discharged in this file. -/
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

theorem pattern_impossible (mkt : Board v ρ B i k j U)
    (pattern : Pattern v ρ B i k j R S)
    (view : Shown (rows ρ i) (pairBook B k j R S) U) : False := by
  cases pattern with
  | KP s => exact s.banKP mkt view
  | TP s => exact s.banTP mkt view
  | TK s alt => exact s.banTK mkt view alt
  | UP s alt => exact s.banUP mkt view alt
  | SP s up fk => exact s.banSP mkt view up fk
  | SK s up fk => exact s.banSK mkt view up fk
  | TJ s via => exact s.banTJ mkt view via

theorem two_broad_impossible (branch : ProtectedStop.BroadCase v C h ρ B c d p) : False := by
  obtain ⟨i,k,j,u,b,x,y,f,z,a,bj⟩ := branch
  obtain ⟨t,up⟩ := a.U
  obtain ⟨w,fk⟩ := a.V
  have s : Sheet v C h ρ B c d p i k j u b x y f z :=
    ⟨⟨a.toCycleFrame,a.highI,a.highK,a.highJ,a.gen,a.bk,bj⟩,
      a.Xi,a.Xk,a.Xj,⟨t,up.tn,Or.inr up.req⟩⟩
  obtain ⟨U,mkt⟩ := s.start ⟨t,up.tn,up.req.2⟩ ⟨w,fk.tn,fk.req.2⟩
  obtain ⟨R,S,pattern,view⟩ := s.menu mkt
  exact pattern_impossible mkt pattern view

theorem high_arena (cyc : CycleFrame v C h ρ B c d p i k j)
    (gen : ∀ r, Function.Injective (value v r))
    (hi : Top v C i h) (hk : Top v C k h) (hj : Top v C j h) :
    ProtectedStop.ArenaCase v C h ρ B c d p :=
  (cyc.dispatch gen hi hk hj).resolve_right two_broad_impossible

end EFXNPlusFive.Homogeneous.Broad
