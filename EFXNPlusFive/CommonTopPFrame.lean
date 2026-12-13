import EFXNPlusFive.CommonTopPFan

/-! [1000]/[1009] The whole M payment is deferred exactly while its
old pad remains on h. A pool comparison uses it only after an actual
release; every other pair is priced against physical current receipts. -/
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

namespace PStart
variable (F : PStart v C rank O p t m h u g z a b)
include F

theorem team (rise : Rise v O A) (arm : ∀ l ∈ O t, Whole v A {b,l})
    (bg : Whole v A {b,g}) (hx : x ∈ insert b (insert g (O t)))
    (hy : y ∈ insert b (insert g (O t))) : Whole v A {x,y} := by
  have L := F.toTwoLow
  have bside (l : G) (hl : l ∈ insert b (insert g (O t))) : Whole v A {b,l} := by
    rcases mem_insert.mp hl with e|hl
    · rw [e,insert_eq_of_mem (mem_singleton_self b)]
      exact fun i => by rw [value,sum_singleton];exact (L.paid.paid i b (F.pc F.bp)).trans (rise i)
    rcases mem_insert.mp hl with e|ht
    · exact e ▸ bg
    exact arm l ht
  rcases mem_insert.mp hx with e|hx'
  · rw [e];exact bside _ hy
  rcases mem_insert.mp hy with e|hy'
  · rw [e,pair_comm];exact bside _ hx
  rcases mem_insert.mp hx' with e|xt
  · rw [e]
    rcases mem_insert.mp hy' with ey|yt
    · rw [ey,insert_eq_of_mem (mem_singleton_self g)]
      exact fun i => by rw [value,sum_singleton];exact (L.paid.paid i g L.spare.mem).trans (rise i)
    rw [pair_comm];exact fun i => ((L.first_cut F.mixed).2.2 i y yt).trans (rise i)
  rcases mem_insert.mp hy' with e|yt
  · rw [e];exact fun i => ((L.first_cut F.mixed).2.2 i x xt).trans (rise i)
  exact (show Whole v O (O t) from F.tsource).restrict F.trial.nn
    (insert_subset xt (singleton_subset_iff.mpr yt)) |>.up rise

theorem six_core : insert u (insert b (insert g (O t))) ⊆ C :=
  insert_subset F.uc (insert_subset (F.pc F.bp) (insert_subset F.toTwoLow.spare.mem
    (F.paid.active t (by simp)).2))

theorem team6 (rise : Rise v O A) (arm : ∀ l ∈ O t, Whole v A {b,l})
    (bg : Whole v A {b,g}) (mu : Whole v A {h,u}) (x : G)
    (hx : x ∈ insert u (insert b (insert g (O t)))) (y : G)
    (hy : y ∈ insert u (insert b (insert g (O t)))) : Whole v A {x,y} := by
  have cap (l : G) (hl : l ∈ C) : Whole v A {l,u} :=
    fun i => (major_pair F.trial.nn F.toTwoLow.hu (F.highest.best i l hl)).trans (mu i)
  rcases mem_insert.mp hx with e|hx'
  · rw [e,pair_comm];exact cap y (F.six_core hy)
  rcases mem_insert.mp hy with e|hy'
  · rw [e];exact cap x (F.six_core hx)
  exact F.team rise arm bg hx' hy'

end PStart

structure PFrame (v : I → G → ℝ) (O : I → Finset G)
    (p t m : I) (h u g z a b x y : G) (R : Finset G)
    (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m {a,y} {h,x} A σ
  fan : Fan (O t) u b x y R
  yhome : HomeGuard v O t {a,y}
  hhome : HomeGuard v O t {h,x}
  seen : Seen v O (insert g R)
  ticket : Whole v A (Ticket O t g z)
  arm : ∀ l ∈ O t, Whole v A {b,l}
  bg : Whole v A {b,g}
  defer : x = u ∨ Whole v A {h,u}

namespace PFrame
variable (D : PFrame v O p t m h u g z a b x y R A σ)
include D

theorem paid_u (F : PStart v C rank O p t m h u g z a b)
    (hc : c ∈ C) (xu : x ≠ u) : Whole v A {c,u} :=
  fun i => (major_pair F.trial.nn F.toTwoLow.hu (F.highest.best i c hc)).trans
    (D.defer.resolve_left xu i)

omit [Fintype I] [Fintype G] in
theorem released (hx : Whole v A {h,x}) : Whole v A {h,u} :=
  D.defer.elim (fun e => e ▸ hx) id

theorem team_free (F : PStart v C rank O p t m h u g z a b)
    (hc : c ∈ insert g R) (hd : d ∈ insert g R) : Whole v A {c,d} := by
  have small (x' : G) (hx : x' ∈ insert g R) :
      x' ∈ insert u (insert b (insert g (O t))) := by
    rcases mem_insert.mp hx with eq|hr
    · simp [eq]
    have hp := D.fan.sub hr
    simp only [mem_insert] at hp ⊢
    tauto
  rcases D.defer with xu|paid
  · have out (l : G) (hl : l ∈ insert g R) : l ∈ insert b (insert g (O t)) := by
      refine (mem_insert.mp (small l hl)).resolve_left ?_
      intro lu
      rw [lu] at hl
      exact D.fan.out_x (xu ▸ (mem_insert.mp hl).resolve_left F.ug)
    exact F.team D.state.rise D.arm D.bg (out c hc) (out d hd)
  exact F.team6 D.state.rise D.arm D.bg paid c (small c hc) d (small d hd)

theorem funding (F : Flip v C rank O p t m h u g z a b) :
    ∃ l ∈ R, v t h + v t h ≤ value v t {a,y} + value v t (R.erase l) := by
  have Y := pair_price v t (F.pt_ne F.ap D.fan.yt)
  have total := F.budget D.fan
  have high := F.high
  rw [pair_price v t (F.au F.ap)] at high
  have cut (l : G) (hl : l ∈ R) : value v t R = v t l + value v t (R.erase l) := by
    simpa only [value,insert_erase hl] using (sum_insert (notMem_erase l R) (f := v t))
  by_cases xb : x = b
  · have ur : u ∈ R := by
      have loc : u ∈ insert u (insert b (O t)) := by simp
      rw [D.fan.all,xb] at loc
      simpa only [mem_insert,F.bu.symm,(F.tu D.fan.yt).symm,false_or] using loc
    have old := F.oldM
    rw [pair_price v t F.toTwoLow.hu] at old
    rw [xb] at total
    exact ⟨u,ur,by linarith only [total,Y,high,old,cut _ ur]⟩
  have br : b ∈ R := by
    have loc : b ∈ insert u (insert b (O t)) := by simp
    rw [D.fan.all] at loc
    simpa only [mem_insert,Ne.symm xb,F.pt_ne F.bp D.fan.yt,false_or] using loc
  have cap := D.hhome t (.refl : Home v O t t)
  rw [pair_price v t (F.pads D.fan.xp).2.1] at cap
  exact ⟨b,br,by linarith only [total,Y,high,cap,cut _ br]⟩

theorem round (F : Flip v C rank O p t m h u g z a b) :
    Round v C O p t m h g a g {a,y} {h,x} (insert g R) A σ := by
  refine ⟨D.state,F.fan_parts D.fan,card_pair (F.pt_ne F.ap D.fan.yt),
    card_pair (F.pads D.fan.xp).2.1,F.four D.fan,by simp,by simp,by simp,by simp,
    F.want,F.toTwoLow.buyer,D.yhome,D.hhome,?_⟩
  by_cases high : v t h ≤ value v t {a,y}
  · exact .inl ⟨high,D.seen⟩
  obtain ⟨l,hl,cap⟩ := D.funding F
  have no : g ∉ R := fun hg => (F.pads (D.fan.sub hg)).2.2.2 rfl
  rw [erase_insert no]
  exact .inr ⟨_,erase_subset l R,by rw [card_erase_of_mem hl,D.fan.three],
    by linarith only [cap,lt_of_not_ge high]⟩

end PFrame

namespace PStart
variable (F : PStart v C rank O p t m h u g z a b)
include F

theorem begin_sweep (D : PLaunch v O p t m h u g z a b A σ) :
    PFrame v O p t m h u g z a b u z (insert b ((O t).erase z)) A σ := by
  have paid := F.bg_paid D.state (F.remaining F.ab F.pp)
    (card_pair (F.pt_ne F.ap F.zt)) F.mc_two (by simp) (by simp [Ticket])
  have start : Seen v O (Ticket O t g z) := by
    obtain ⟨i,gt⟩ := F.strict;exact ⟨i,gt.le⟩
  refine ⟨by rw [← F.topPair];exact D.state,F.first_fan,D.home,
    by rw [← F.topPair];exact F.mhome,?_,D.ticket,fun _ hx => F.all_b D hx,paid,.inl rfl⟩
  rw [insert_comm g b];exact start.up F.trial.nn (subset_insert ..)

end PStart

#print axioms PFrame.team_free
#print axioms PFrame.round
#print axioms PStart.begin_sweep

end
end EFXNPlusFive.CommonTopMenu
