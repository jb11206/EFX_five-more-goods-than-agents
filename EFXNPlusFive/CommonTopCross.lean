import EFXNPlusFive.CommonTopSourceExit

/-! The actual two-anchor crossing [971] §3. Both assignments of
the original P pair are tested. Granting the opposite arm would
make the original strict request a+g a free, guarded pair. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {s : I} {Q J : Finset G} {q y w l : G}

namespace Departure
variable (D : Departure v C O p t m h u g z x y J A σ)
include D

omit [Fintype I] [Fintype G] in
theorem split (ab : a ≠ b) (pp : O p = {a,b}) :
    Parts C {a,y} (insert b J) {h,x} := by
  have fresh : b ∉ ({a,y} : Finset G) :=
    by simp [ab.symm,D.ne (show b ∈ O p by rw [pp];simp)]
  have S : Parts C J (insert b {a,y}) {h,x} := by
    rw [show insert b ({a,y} : Finset G) = insert y (O p) by
      rw [pp]; ext l;simp only [mem_insert,mem_singleton];tauto]
    exact D.physical
  exact S.back fresh

theorem forced_arm (F : FiveLow v C rank O p t m h u g)
    (ab : a ≠ b) (pp : O p = {a,b}) (gj : g ∈ J) (wants : Wants v O t {a,g}) :
    Whole v A {b,y} ∧ ¬ Whole v A {a,y} := by
  have ha : a ∈ O p := by rw [pp];simp
  have hb : b ∈ O p := by rw [pp];simp
  have bg : Whole v A {b,y} := by
    by_contra bad
    obtain ⟨_,B,τ,ready,_⟩ := D.serve F hb bad
    have S := D.split ab.symm (show O p = {b,a} by rw [pp,pair_comm])
    have ag : a ≠ g := fun he => F.toTwoLow.spare.free p (he ▸ ha)
    have home := ready.house F.trial.toSelected
      (S.into (card_pair (D.ne hb)).ge (card_pair ag).ge
        (card_pair (F.off D.xu)).ge
        (insert_subset_insert a (singleton_subset_iff.mpr gj)))
      (F.toTwoLow.pair_guarded ((F.toTwoLow.paid.active p (by simp)).2 hb) D.yc)
      (F.toTwoLow.pair_guarded ((F.toTwoLow.paid.active p (by simp)).2 ha)
        F.toTwoLow.spare.mem) (F.h_guard D.xu)
    obtain ⟨i,path,strict⟩ := wants
    exact home.member i path strict
  refine ⟨bg,?_⟩
  obtain ⟨c,hc,bad⟩ := D.trigger F
  rw [pp,mem_insert,mem_singleton] at hc
  rcases hc with eq|eq
  · rwa [eq] at bad
  rw [eq] at bad
  exact (bad bg).elim

end Departure

/-- First crossing state. The unreleased pair b+x is not asserted
to be paid. The other cross b+w still requires the next argument
unless w is the original alternating pad z. -/
structure FirstCross (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (h u g z a b x y w : G) (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m {a,y} {h,x} A σ
  pp : O p = {a,b}
  arms : a ≠ b
  tt : O t = {x,y,w}
  xt : x ∈ O t
  yt : y ∈ O t
  yx : y ≠ x
  yz : y ≠ z
  wx : w ≠ x
  wy : w ≠ y
  wants : Wants v O t {a,g}
  hhome : HomeGuard v O t {h,x}
  yhome : HomeGuard v O t {a,y}
  jpaid : Whole v A {w,g,u}
  bypaid : Whole v A {b,y}
  seen : Seen v O {w,g,u}
  history : x = z ∨ (w = z ∧ Whole v A {h,z})
  physical : Parts C {a,y} (insert b {w,g,u}) {h,x}

namespace Departure
variable (D : Departure v C O p t m h u g z x y J A σ)
include D

theorem cross (F : FiveLow v C rank O p t m h u g) (msrc : Source v O m)
    (zt : z ∈ O t) (ab : a ≠ b) (pp : O p = {a,b}) (wants : Wants v O t {a,g}) :
    ∃ w B τ, FirstCross v C O p t m h u g z a b x y w B τ := by
  obtain ⟨w,wx,wy,tt,jform,history⟩ := D.low_form F msrc zt
  obtain ⟨yt,yz⟩ := D.second F msrc
  have ha : a ∈ O p := by rw [pp];simp
  obtain ⟨bycap,bad⟩ := D.forced_arm F ab pp (by rw [jform];simp) wants
  obtain ⟨guard,B,τ,pose,rise⟩ := D.serve F ha bad
  have seen : Seen v O J :=
    ⟨σ.symm p,by rw [← D.state.left (σ.apply_symm_apply p)];exact D.state.rise _⟩
  have hist := history.imp_right (fun h' => And.intro h'.1 (h'.2.up rise))
  refine ⟨w,B,τ,pose,pp,ab,tt,D.xt,yt,D.yx,yz,wx,wy,wants,D.hhome,D.home_mixed F ha,
    ?_,bycap.up rise,?_,hist,?_⟩
  · rw [← jform];exact guard.up rise
  · rwa [← jform]
  rw [← jform];exact D.split ab pp

end Departure

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem first_cross (msrc : Source v O m) (hz : z ∈ O t)
    (bid : value v k (O k) < value v k (insert g ((O t).erase z)))
    (mk : Walk (Arrow v O) m k) :
    ∃ a b x y w B τ, FirstCross v C O p t m h u g z a b x y w B τ := by
  obtain ⟨a,ha,i,path,_,_,ask,_⟩ := L.layout.low_sources.2.2
  obtain ⟨b,ab,pp⟩ := split_pair L.pair ha
  obtain ⟨x,y,J,A,σ,D⟩ := L.departure msrc hz bid mk
  exact ⟨a,b,x,y,D.cross (L.five msrc hz bid mk) msrc hz ab pp ⟨i,path,ask⟩⟩

end TwoLow

#print axioms Departure.forced_arm
#print axioms TwoLow.first_cross

end
end EFXNPlusFive.CommonTopMenu
