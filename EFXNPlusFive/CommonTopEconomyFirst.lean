import EFXNPlusFive.CommonTopEconomyBase

/-! [1034,1063] A real first release on a fixed, arbitrarily chosen cone row; all four-pool pairs are bought at original receipts. -/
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

structure OpenAlt (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g z a b : G) : Prop
    extends Calm v C rank O p t m h u g where
  zt : z ∈ O t
  pp : O p = {a,b}
  ab : a ≠ b
  want : Wants v O t {a,g}
  strict : ∃ i, value v i (O i) < value v i (Alt O t g z)

namespace OpenAlt
variable (F : OpenAlt v C rank O p t m h u g z a b)
include F

theorem ap : a ∈ O p := by rw [F.pp];simp
theorem bp : b ∈ O p := by rw [F.pp];simp
theorem ax (yt : y ∈ O t) : a ≠ y := F.distinct_pt F.ap yt
theorem bx (yt : y ∈ O t) : b ≠ y := F.distinct_pt F.bp yt
theorem bg : b ≠ g := fun e => F.toTwoLow.spare.free p (e ▸ F.bp)
theorem bt : b ∉ O t := fun ht => F.bx ht rfl
theorem loose (yt : y ∈ O t) : Parts C {a,y} (Loose O t b g y) (O m) :=
  F.side_parts yt F.pp F.ab

theorem size (yt : y ∈ O t) : (Loose O t b g y).card = 4 := by
  change (insert b (Alt O t g y)).card = 4
  rw [card_insert_of_notMem (show b ∉ Alt O t g y by simp [Alt,F.bg,F.bt]),F.alt_three yt]

theorem start (tk : Home v O t k)
    (fund : FundedAt v O k h (Alt O t g z) (insert z (O p))) :
    ∃ B τ, Pose v O p t m {a,z} (O m) B τ ∧ HomeGuard v O t {a,z} ∧
      Whole v O {b,z} := by
  obtain ⟨i,bid⟩ := F.strict
  obtain ⟨A,σ,D⟩ := F.place F.zt bid
  have here : FundedAt v A k h (Alt O t g z) (insert z (O p)) := by
    rcases fund with high|⟨Y,sub,yy,yg,high⟩
    · exact .inl high
    exact .inr ⟨Y,sub,yy,guard_up yg D.rise,high⟩
  have bz := F.opposite_arm F.zt F.ap F.bp F.ab F.want D
  have up := mono_value F.trial.nn p (subset_insert z (O p))
  have bad := F.not_full D (F.parts F.zt) (F.alt_heads F.zt) tk here
    ⟨p,(F.setup.cap p).trans up,Heads.raise (F.alt_heads F.zt p) up⟩
  have miss : ¬ Whole v A {a,z} := fun pay => bad (F.arm_pay F.pp D.rise pay bz)
  have house := F.t_arm F.zt F.ap D
  obtain ⟨s,_,B,src,_,_,act⟩ := launch D.clear (house.at_home D.home) miss
  have sub : ({a,z} : Finset G) ⊂ insert z (O p) := by
    refine ⟨insert_subset (mem_insert_of_mem F.ap) (singleton_subset_iff.mpr (by simp)),?_⟩
    exact fun e => (show b ∉ ({a,z} : Finset G) by simp [F.ab.symm,F.bx F.zt])
      (e (mem_insert_of_mem F.bp))
  have slot := F.active D (F.parts F.zt) (by rw [F.alt_three F.zt];decide)
    (F.alt_heads F.zt) tk here sub (card_pair (F.ax F.zt)).ge
    (guard_up (F.pair_guarded (F.pc F.ap) (F.tc F.zt)) D.rise) src act
  obtain ⟨τ,next⟩ := D.shift_left slot act
  exact ⟨_,_,next,house,bz⟩

theorem old_bank (E : Pose v O p t m {a,z} (O m) A σ) (bz : Whole v O {b,z}) :
    ∀ l ∈ insert g (O t), Whole v O {b,l} := by
  have S := F.loose F.zt
  intro l hl
  by_cases eq : l = z
  · rw [eq];exact bz
  have lc : l ∈ C := (insert_subset F.toTwoLow.spare.mem (F.paid.active t (by simp)).2) hl
  have bl : b ≠ l := by
    rcases mem_insert.mp hl with lg|lt'
    · exact lg ▸ F.bg
    exact F.bx lt'
  have lq : l ∈ Loose O t b g z := by
    rcases mem_insert.mp hl with lg|lt'
    · simp [Loose,Ticket,lg]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨eq,lt'⟩))
  have part := S.into (card_pair (F.ax F.zt)).ge (card_pair bl).ge F.mc_two.ge
    (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr lq))
  have house := E.house F.trial.toSelected part
    (F.pair_guarded (F.pc F.ap) (F.tc F.zt)) (F.pair_guarded (F.pc F.bp) lc)
    (fun i => F.paid.efx i m)
  intro i
  by_cases ti : Home v O t i
  · exact house i ti
  rcases mem_insert.mp hl with lg|lt'
  · rw [lg];exact F.shut_p F.bp i (F.origin ti)
  obtain ⟨j,tj,bid⟩ := F.want
  exact le_of_not_gt (fun req =>
    F.trial.no_crossed_arms (by simp) (by simp) (distinct F.paid).1 F.bp F.ap F.ab.symm lt'
      F.toTwoLow.spare.mem (Or.inr F.toTwoLow.spare.free) (F.distinct_tg lt')
      (F.origin ti) tj ti req bid.le)

end OpenAlt

#print axioms OpenAlt.start
#print axioms OpenAlt.old_bank

end
end EFXNPlusFive.CommonTopMenu
