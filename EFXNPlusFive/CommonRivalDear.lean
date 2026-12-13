import EFXNPlusFive.CommonRivalYExchange

/-! The last no-positive alternative. Both high pairs are paid on
the real board, so compare the second high pair with a+u at t.
Each comparison leads to a physically different terminal search. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
variable {V : I → Finset G} {l n o : I} {f L pad : G} {π : Equiv.Perm I}
variable {D U T : Finset G} {α : G} {ρ : Equiv.Perm I}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0


theorem hk_guard {cst : ℝ}
    (tz : value v s {h,z} ≤ cst) (ty' : value v s {h,y} ≤ cst)
    (zy' : value v s {z,y} ≤ cst) : Heads v s {h,z,y} cst := by
  apply pad_heads R0.trial.nn (card_pair R0.zy) zy'
  intro f hf
  rw [pair_comm]
  rcases mem_insert.mp hf with eq|eq
  · rw [eq];exact tz
  rw [mem_singleton.mp eq];exact ty'

theorem Switch.silent (turn : R0.Switch V ρ d) (prot : R0.Protection)
    (noA : ∀ r, InsideY v O t m r → value v r {a,u} ≤ value v r (O r))
    (hz : ∀ r, OffThree p t m r → value v r {h,z} ≤ value v r (V r))
    (hy : ∀ r, OffThree p t m r → value v r {h,y} ≤ value v r (V r)) : False := by
  have rack := Switch.z_rack R0 turn
  have part := R0.n_parts
  rcases le_total (value v t {a,u}) (value v t {h,y}) with dear|cheap
  · exact Switch.n_terminal R0 turn prot noA hz rack (fun _ _ => rfl) (fun _ _ => le_rfl)
      part (.inr (.inr ⟨h,y,rfl,fun _ => le_rfl,fun l => R0.highest.best l _ (R0.tc R0.yt)⟩)) dear
  have bank : Whole v O {z,y} := R0.f_pair R0.initial (by simp [R0.zt]) (by simp [R0.yt])
  have tz := R0.nomix_t prot noA
  have gain := R0.t_bound.le.trans tz
  have at_t := R0.hk_guard tz cheap ((bank t).trans gain)
  have sub : ({z,y} : Finset G) ⊆ insert g (O t) := by simp [insert_subset_iff,R0.zt,R0.yt]
  have at_m := R0.hk_guard (R0.dear (.inr rfl)).le (Switch.m_high R0 turn).le
    ((mono_value R0.trial.nn m sub).trans R0.mquad)
  have out (r) (ro : OffThree p t m r) := R0.hk_guard
    (hz r ro) (hy r ro) ((bank r).trans (turn.pose.rise r))
  have pc : ({h,z,y} : Finset G) ⊆ C :=
    insert_subset R0.highest.label (insert_subset (R0.tc R0.zt) (singleton_subset_iff.mpr (R0.tc R0.yt)))
  exact Switch.terminal R0 turn rack (fun _ _ => rfl) R0.mixed_parts.reverse
    (.inr (.inr ⟨a,u,rfl,fun i => R0.highest.best i _ (R0.pc R0.ap),fun i => R0.highest.best i _ R0.uc⟩))
    gain at_t at_m out pc (.inr (by simp [insert_subset_iff]))
    ((atom_le R0.trial.nn p (by simp : h ∈ ({h,z,y} : Finset G))).trans (le_max_left _ _))

end Rivals
#print axioms Rivals.Switch.dear_z
#print axioms Rivals.Switch.dear_y
#print axioms Rivals.Switch.silent
end
end EFXNPlusFive.CommonTopMenu
