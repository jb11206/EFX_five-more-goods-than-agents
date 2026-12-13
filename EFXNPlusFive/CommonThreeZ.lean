import EFXNPlusFive.CommonThreeMove
import EFXNPlusFive.CommonRivalData
import EFXNPlusFive.CommonRivalFunds
import EFXNPlusFive.CommonSwapChoice

/-! The two exterior inventories before and after a genuine Y mount.
The already-seated label w stays reserved for p or m. The first Y
label s enters the reserve exactly when its slot receives a+u. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem y_off (yd : InsideY v O t m d) : OffThree p t m d :=
  ⟨⟨fun eq => R0.outside (eq ▸ yd.1),yd.2.2⟩,yd.2.1⟩

theorem z_alt : ThreeRack v h (Alt O t g z) p t m {w,a,u,h,z,b} A := by
  have size : 2 ≤ (Alt O t g z).card := by rw [R0.alt_three R0.zt];decide
  have stage := R0.toTwoLow.desk_stage R0.inside R0.pose (R0.toTwoLow.alt_parts R0.zt) size R0.bare
  have eq : insert w (insert z (O p) ∪ O m) = ({w,a,u,h,z,b} : Finset G) := by
    rw [R0.pp,R0.topPair]
    ext r;simp only [mem_insert,mem_singleton,mem_union];tauto
  rw [eq] at stage
  refine ⟨stage.sep,stage.vacant,stage.cover,stage.free,stage.uniq,?_,?_⟩
  · exact fun r ro rt => (stage.shape r ro rt).imp_right Or.inl
  exact fun r _ _ => ⟨(R0.setup.cap r).trans (R0.pose.rise r), heads_of_ge R0.trial.nn (R0.paid_alt r)⟩

theorem Switch.z_stage (turn : R0.Switch V ρ l) :
    Stage {b,x,g} {w,a,u,h,z,y} p m t V := by
  have size : 2 ≤ ({b,x,g} : Finset G).card := by rw [R0.j_size];decide
  have parts := R0.toTwoLow.swapped_parts R0.pp R0.xt
  rw [pair_comm g x] at parts
  have stage := R0.toTwoLow.desk_stage R0.inside turn.pose parts size turn.held
  have eq : insert w (insert a ((O t).erase x) ∪ O m) = ({w,a,u,h,z,y} : Finset G) := by
    rw [R0.tt,R0.topPair,erase_insert_of_ne R0.zx,erase_insert (by simp [R0.xy])]
    ext r;simp only [mem_insert,mem_singleton,mem_union];tauto
  rwa [eq] at stage

theorem Switch.z_rack (turn : R0.Switch V ρ l) :
    ThreeRack v h {b,x,g} p t m {w,a,u,h,z,y} V := by
  have stage := Switch.z_stage R0 turn
  refine ⟨stage.sep,stage.vacant,stage.cover,stage.free,stage.uniq,?_,?_⟩
  · exact fun r ro rt => (stage.shape r ro rt).imp_right Or.inl
  exact fun r _ _ => ⟨(R0.setup.cap r).trans (turn.pose.rise r),Heads.raise (R0.j_old r) (turn.pose.rise r)⟩

omit R0 in
theorem y_gain (still : Still v O t V) (yd : InsideY v O t m d)
    (run : Mount v O d (InsideY v O t m) (fun D => D = {a,u}) {a,u} π) :
    ∀ n, value v n (V n) ≤ value v n (switched V π d {a,u} n) := by
  intro n
  by_cases yn : InsideY v O t m n
  · have later := run.stays n yn
    rw [still n yn.1]
    have eq : switched V π d {a,u} n = seated O d {a,u} π n := by
      by_cases end' : π n = d
      · rw [seated_at end'];simp [switched,end']
      rw [seated_off end']
      simp [switched,end',still _ later.1]
    rw [eq];exact run.gain n
  have nd : n ≠ d := fun eq => yn (eq.symm ▸ yd)
  simp [switched,run.fixed n yn,nd]

theorem z_install (rack : ThreeRack v h D p t m {w,a,u,h,z,f} V)
    (still : Still v O t V) (zf : f ≠ a ∧ f ≠ u) (start : Starting v O t m a u d s)
    (run : Mount v O d (InsideY v O t m) (fun D => D = {a,u}) {a,u} π) :
    ThreeRack v h D p t m {s,w,h,z,f} (switched V π d {a,u}) := by
  have yd := start.path.1
  have here := (still d yd.1).trans start.held
  have od := R0.y_off yd
  have sf := rack.free d od.1 od.2 s (by rw [here];simp)
  have fp := run.fixed p (fun ep => R0.outside ep.1)
  have fm := run.fixed m (fun ep => ep.2.2 rfl)
  have ft := run.fixed t (fun ep => ep.2.1 rfl)
  have shape : Regular v (fun i => v i h) D {a,u} := .inr (.inr
    ⟨a,u,rfl,fun i => R0.highest.best i a (R0.pc R0.ap),fun i => R0.highest.best i u R0.uc⟩)
  apply rack.switch od π fp fm ft _ _ _ _ shape (fun i _ => y_gain still yd run i)
  · intro c;rw [here];simp only [mem_insert,mem_singleton];tauto
  intro c hc
  have aw : a ≠ w := fun e => R0.wc (e ▸ R0.pc R0.ap)
  have uw : u ≠ w := fun e => R0.wc (e ▸ R0.uc)
  have ah : a ≠ h := fun e => (distinct R0.paid).2.1 (R0.paid.unique _ _ _ R0.ap (e.symm ▸ R0.toTwoLow.at_m))
  have uz : u ≠ z := fun e => (distinct R0.paid).2.2 (R0.paid.unique _ _ _ R0.zt (e ▸ R0.toTwoLow.at_u))
  simp only [mem_insert,mem_singleton,not_or] at sf
  rcases mem_insert.mp hc with ec|ec
  · rw [ec];simp [Ne.symm sf.2.1,aw,ah,R0.distinct_pt R0.ap R0.zt,zf.1.symm]
  rw [mem_singleton.mp ec];simp [Ne.symm sf.2.2.1,uw,R0.toTwoLow.hu.symm,uz,zf.2.symm]

theorem positive_board (start : Starting v O t m a u d s)
    (run : Mount v O d (InsideY v O t m) (fun D => D = {a,u}) {a,u} π) :
    ThreeRack v h (Alt O t g z) p t m {s,w,h,z,b} (switched A π d {a,u}) :=
  R0.z_install R0.z_alt R0.pose.home ⟨R0.ab.symm,R0.distinct_pu R0.bp⟩ start run

theorem Switch.positive_board (turn : R0.Switch V ρ l) (start : Starting v O t m a u d s)
    (run : Mount v O d (InsideY v O t m) (fun D => D = {a,u}) {a,u} π) :
    ThreeRack v h {b,x,g} p t m {s,w,h,z,y} (switched V π d {a,u}) := by
  have yu : y ≠ u := fun e => (distinct R0.paid).2.2
    (R0.paid.unique _ _ _ R0.yt (e.symm ▸ R0.toTwoLow.at_u))
  exact R0.z_install (Switch.z_rack R0 turn) turn.pose.home
    ⟨(R0.distinct_pt R0.ap R0.yt).symm,yu⟩ start run

end Rivals
end EFXNPlusFive.CommonTopMenu
