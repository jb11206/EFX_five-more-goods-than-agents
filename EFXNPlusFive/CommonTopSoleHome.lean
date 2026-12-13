import EFXNPlusFive.CommonTopSoleCentre
import EFXNPlusFive.CommonTOnlyRegion

/-! [1379] Any row reached from t can be served by h+b if it covers the whole T+g deletion bill. The unused root gets the full four-set. -/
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

open EFXNPlusFive.CommonReach
variable {R U V W : Finset G}

namespace Sole
variable (F : Sole v C rank O p t m h u g a b)
include F

theorem allot (ti : Home v O t i) :
    ∃ r, ∃ σ : Equiv.Perm I, σ p = p ∧ σ i = m ∧ σ r = t ∧ v r h ≤ value v r (O t) ∧
      ∀ j, j ≠ i → j ≠ r → σ j = j ∨ Arrow v O j (σ j) := by
  obtain ⟨pt,pm,tm⟩ := distinct F.paid
  by_cases mi : Home v O m i
  · obtain ⟨σ,rt⟩ := route (show Clear (Arrow v O) from F.trial.clear) mi
    have fp : σ p = p := fix_source rt F.psource pm.symm
    have ft : σ t = t := fix_source rt F.tsource tm.symm
    exact ⟨t,σ,fp,rt.endslot,ft,F.setup.cap t,fun j ji _ => rt.loose j ji⟩
  obtain ⟨σ,rt⟩ := route (show Clear (Arrow v O) from F.trial.clear) ti
  have fp := fix_source rt F.psource pt.symm
  have fm : σ m = m := by_contra (fun ne => mi (rt.along _ ne).2)
  refine ⟨m,σ.trans (Equiv.swap t m),?_,?_,?_,F.m_bill_T.1,?_⟩
  · simp [fp,Equiv.swap_apply_of_ne_of_ne pt pm]
  · simp [rt.endslot]
  · simp [fm]
  intro j ji jm
  have nt : σ j ≠ t := fun eq => ji (σ.injective (eq.trans rt.endslot.symm))
  have nm : σ j ≠ m := fun eq => jm (σ.injective (eq.trans fm.symm))
  simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne nt nm] using rt.loose j ji

theorem refuse (ti : Home v O t i) : ¬ Quota v O t g h i (value v i {h,b}) := by
  intro enough
  obtain ⟨r,σ,fp,im,rt,high,rest⟩ := F.allot ti
  obtain ⟨pt,pm,tm⟩ := distinct F.paid
  apply F.prepare F.front (card_pair F.au) (card_pair F.hb) σ
  intro j
  by_cases jp : j = p
  · simpa [jp,fp,board] using F.quota_A
  by_cases ji : j = i
  · simpa [ji,im,pm.symm,tm.symm,board] using enough
  by_cases jr : j = r
  · simpa [jr,rt,pt.symm,board] using F.pool_quota high
  have np : σ j ≠ p := fun eq => jp (σ.injective (eq.trans fp.symm))
  have nt : σ j ≠ t := fun eq => jr (σ.injective (eq.trans rt.symm))
  have nm : σ j ≠ m := fun eq => ji (σ.injective (eq.trans im.symm))
  simp only [board,ite_eq_right np,ite_eq_right nt,ite_eq_right nm]
  apply (F.quota_other jp).up
  rcases rest j ji jr with eq|gain
  · rw [eq]
  exact le_of_lt gain

theorem small_arm (ti : Home v O t i) (xc : x ∈ C) : value v i {b,x} ≤ value v i (O i) := by
  have ip : i ≠ p := fun e => F.outside (e ▸ ti)
  have cap := le_of_not_gt (fun gt => F.refuse ti ((F.quota_other ip).up gt.le))
  rw [pair_comm b x]
  exact (major_pair F.trial.nn F.hb (F.highest.best i x xc)).trans cap

theorem arm_demand : ∃ j, TOnly v O p t m j ∧ value v j (O j) < value v j {a,g} := by
  obtain ⟨x,xp,i,ti,np,nm,bid,_⟩ := F.layout.low_sources.2.2
  rw [F.pp,mem_insert,mem_singleton] at xp
  rcases xp with eq|eq
  · rw [eq] at bid
    exact ⟨i,⟨ti,np,nm⟩,bid⟩
  rw [eq] at bid
  exact ((F.small_arm ti F.spare.mem).not_gt bid).elim

theorem bank (x) (hx : x ∈ insert g (O t)) : Whole v O {b,x} := by
  intro i
  by_cases ti : Home v O t i
  · exact F.small_arm ti ((insert_subset F.spare.mem (F.paid.active t (by simp)).2) hx)
  rcases mem_insert.mp hx with eq|xt
  · rw [eq];exact F.shut_p F.bp i (F.origin ti)
  obtain ⟨j,tj,bid⟩ := F.arm_demand
  exact le_of_not_gt (fun req =>
    F.trial.no_crossed_arms (by simp) (by simp) (distinct F.paid).1 F.bp F.ap F.ab.symm xt
      F.spare.mem (Or.inr F.spare.free) (F.distinct_tg xt)
      (F.origin ti) tj.1 ti req bid.le)

theorem zone : ∃ z, Zone v C rank O p t m h u g z a b := by
  obtain ⟨j,tj,ag⟩ := F.arm_demand
  obtain ⟨z,hz,i,want⟩ := F.alternate_buyer
  exact ⟨z,⟨F.toCalm,hz,F.pp,F.ab,⟨j,tj.1,ag⟩,i,want⟩,F.bank⟩

end Sole

#print axioms Sole.refuse
#print axioms Sole.arm_demand
#print axioms Sole.bank

end
end EFXNPlusFive.CommonTopMenu
