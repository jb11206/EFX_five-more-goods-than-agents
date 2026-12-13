import EFXNPlusFive.CommonFanPrice
import EFXNPlusFive.CommonLastMenu
import EFXNPlusFive.CommonTopPJoin

/-! The sole residual uncovered alternate at a maximal p-sweep.
If every T-minus-one alternate is paid at any initial comparison,
the final menu forces a complete physical allocation. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B N : I → Finset G} {Q J Y : Finset G} {q y w c d l : G} {s : I}
variable {d₀ d₁ : I} {X : Finset I}

variable {R N₀ N₁ : Finset G} {l₁ l₂ : G}

namespace PFrame
variable (D : PFrame v O p t m h u g z a b x y R A σ)
include D

theorem missing (F : Flip v C rank O p t m h u g z a b)
    (top : Peak v O p t m h u g z a b A) :
    ∃ l w, z ≠ l ∧ l ∈ O t ∧ O t = {x,y,w} ∧
      ((x = z ∧ y = l) ∨ (x = l ∧ y = z)) ∧
      Whole v O (Ticket O t g w) ∧ ¬ Whole v A (Ticket O t g l) := by
  obtain ⟨c,hc,B,τ,Z⟩ := D.joined F top
  have guard := D.final_guard F Z
  obtain ⟨high,bill|⟨w,tt,labels,cb,grab,low,price⟩⟩ := D.final_price F hc
  · have L := F.toTwoLow
    have left := L.at_high L.h_core (F.pads (D.fan.sub hc)).1
    have hp (i) := Heads.raise (left i) ((L.paid.paid i h L.h_core).trans (Z.state.rise i))
    exact (F.trial.no (Z.state.finish_menu F.trial.nn F.paid (D.final_parts F hc)
      (Subset.refl _) (Subset.refl _)
      (fun i => ⟨hp i,guard i,guard_up (D.final_ticket F hc) Z.gain.rise i⟩)
      ⟨Heads.raise (left t) high,covered F.trial.nn le_rfl,bill⟩)).elim
  have xt : x ∈ O t := by rw [tt];simp
  have wt : w ∈ O t := by rw [tt];simp
  have block := F.blocked wt price.le
  have oldM := D.defer.resolve_left (F.tu xt)
  have not_all : ¬ (∀ q ∈ O t, Whole v A (Ticket O t g q)) := by
    intro all
    have state := Z.state
    have control := D.plain F
    rw [labels] at control
    have more := D.final_gain F Z
    rw [grab,cb] at state
    rw [grab] at more
    have gain := (max_le (oldM (τ.symm m)) (control (τ.symm m))).trans_lt more
    exact F.last_menu state tt low gain guard (oldM.up Z.gain.rise)
      (fun q qt => (all q qt).up Z.gain.rise)
  push Not at not_all
  obtain ⟨l,lt',miss⟩ := not_all
  have zl : z ≠ l := fun eq => miss (eq ▸ D.ticket)
  have lw : l ≠ w := fun eq => miss (eq ▸ (block.up D.state.rise))
  have zw : z ≠ w := fun eq => (F.big.1.trans price).ne (congrArg (v t) eq)
  have loc := F.zt
  refine ⟨l,w,zl,lt',tt,?_,block,miss⟩
  rw [tt,mem_insert,mem_insert,mem_singleton] at loc lt'
  rcases loc with zx|zy|zw'
  · exact .inl ⟨zx.symm,((lt'.resolve_left (fun lx => zl (zx.trans lx.symm))).resolve_right lw).symm⟩
  · exact .inr ⟨(lt'.resolve_right (not_or.mpr
      ⟨fun ly => zl (zy.trans ly.symm),lw⟩)).symm,zy.symm⟩
  exact (zw zw').elim

theorem full_stop (F : Flip v C rank O p t m h u g z a b)
    (all : ∀ q ∈ O t, Whole v A (Ticket O t g q)) : False := by
  obtain ⟨_,_,_,_,_,next,up,top⟩ := get_peak
    (show InMotion v O p t m h u g z a b A from ⟨_,_,_,_,D⟩)
  obtain ⟨l,_,_,hl,_,_,_,miss⟩ := next.missing F top
  exact miss ((all l hl).up up)

end PFrame

#print axioms PFrame.missing
#print axioms PFrame.full_stop

end
end EFXNPlusFive.CommonTopMenu
