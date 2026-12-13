import EFXNPlusFive.CommonRivalStock
import EFXNPlusFive.CommonThreePrices

/-! The last X search uses actual W holders and the new terminal's
own deletion bill. The terminal may be the exposed high pair or either
of the two larger tickets. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem terminal_start (az : ({a,z} : Finset G) ⊆ P ∨ ({h,z} : Finset G) ⊆ P) :
    ∃ r, InX v O p t r ∧ value v r (O r) ≤ value v r P := by
  obtain ⟨r,xr,_,bid⟩ := R0.exit
  have rise := (R0.pose.rise r).trans bid.le
  refine ⟨r,xr,rise.trans ?_⟩
  rcases az with l|l
  · exact mono_value R0.trial.nn r l
  exact (major_pair R0.trial.nn (R0.hz_ne R0.zt) (R0.highest.best r a (R0.pc R0.ap))).trans
    (mono_value R0.trial.nn r l)

theorem Switch.exterior (turn : R0.Switch V ρ l) {L : I → ℝ}
    (cost : ∀ r, ¬ Home v O t r → L r ≤ value v r (O r))
    (same : ∀ r, InX v O p t r → W r = V r)
    (arena : Wake.Arena v L {b,x,g} (board W p t m P T {w}) p)
    (pc : P ⊆ C) (az : ({a,z} : Finset G) ⊆ P ∨ ({h,z} : Finset G) ⊆ P)
    (budget : L p ≤ max (value v p P) (value v p {b,x,g})) : False := by
  have hp : board W p t m P T {w} p = P := by simp [board]
  apply Wake.exterior R0.trial arena R0.outside
    (fun r out => ⟨cost r out,R0.j_old r⟩) _
    (by rwa [hp]) (by rw [hp];exact R0.terminal_start az) (by rwa [hp])
  intro r off rp
  have rt : r ≠ t := fun e => off (e.symm ▸ (.refl : Home v O t t))
  have rm : r ≠ m := fun e => off (e.symm ▸ R0.inside)
  rw [show board W p t m P T {w} r = V r by simp [board,rp,rt,rm,same r ⟨rp,off⟩]]
  by_cases hit : ρ r = p
  · exact .inl (turn.pose.left hit)
  have away := turn.pose.frozen.out off
  have nt : ρ r ≠ t := fun e => away (e.symm ▸ (.refl : Home v O t t))
  have nm : ρ r ≠ m := fun e => away (e.symm ▸ R0.inside)
  obtain ⟨f,fc,bare⟩ := R0.paid.bare (ρ r) (by simp [hit,nt,nm])
  exact .inr ⟨ρ r,f,away,fc,bare,(turn.pose.aside hit nm).trans bare⟩

theorem Switch.terminal (turn : R0.Switch V ρ l)
    (rack : ThreeRack v h {b,x,g} p t m U W)
    (same : ∀ r, InX v O p t r → W r = V r)
    (part : Parts U P {w} T)
    (regT : Regular v (fun i => v i h) {b,x,g} T)
    (ta : value v t (O t) ≤ value v t T)
    (tp : Heads v t P (value v t T)) (mp : Heads v m P (v m w))
    (out : ∀ r, OffThree p t m r → Heads v r P (value v r (W r)))
    (pc : P ⊆ C) (az : ({a,z} : Finset G) ⊆ P ∨ ({h,z} : Finset G) ⊆ P)
    (budget : v p h ≤ max (value v p P) (value v p {b,x,g})) : False := by
  have arena := Wake.arena rack R0.trial.nn part (.inr (.inl ⟨w,rfl⟩)) regT
    (by rw [value,sum_singleton];exact ⟨R0.j_pay_m,mp⟩) ⟨(R0.j_pay_at t).mono ta,tp⟩ out
  exact Switch.exterior R0 turn (fun r _ => R0.setup.cap r) same arena pc az budget

end Rivals
#print axioms Rivals.Switch.terminal
end
end EFXNPlusFive.CommonTopMenu

