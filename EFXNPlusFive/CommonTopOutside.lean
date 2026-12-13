import EFXNPlusFive.CommonOneVacancy
import EFXNPlusFive.CommonTransplant
import EFXNPlusFive.CommonPaidClose
import EFXNPlusFive.CommonTopPMissing

/-! [1000]/[1009]/[1013] Complete original outside-m exclusion. Choose
a first disputed alternate without any m-reachable buyer if possible.
Then a missing second type must have an m-reachable buyer, and a
single physical transplant makes every remaining type paid. -/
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

def Picked (v : I → G → ℝ) (O : I → Finset G) (t m : I) (g z : G) : Prop :=
  (∀ i, value v i (O i) < value v i (Ticket O t g z) → ¬ Home v O m i) ∨
  (∀ l ∈ O t, (∃ i, value v i (O i) < value v i (Ticket O t g l)) →
    ∃ i, Home v O m i ∧ value v i (O i) < value v i (Ticket O t g l))

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem preferred :
    ∃ z ∈ O t, ∃ i, value v i (O i) < value v i (Ticket O t g z) ∧ Picked v O t m g z := by
  by_cases all : ∀ l ∈ O t, (∃ i, value v i (O i) < value v i (Ticket O t g l)) →
      ∃ i, Home v O m i ∧ value v i (O i) < value v i (Ticket O t g l)
  · obtain ⟨z,hz,i,bid⟩ := L.alternate_buyer
    exact ⟨z,hz,i,bid,.inr all⟩
  push Not at all
  obtain ⟨z,hz,⟨i,bid⟩,none⟩ := all
  exact ⟨z,hz,i,bid,.inl (fun j buy off => (none j off).not_gt buy)⟩

end TwoLow

namespace PFrame
variable (D : PFrame v O p t m h u g z a b x y R A σ)
include D

theorem impossible (F : Flip v C rank O p t m h u g z a b)
    (pick : Picked v O t m g z) (top : Peak v O p t m h u g z a b A) : False := by
  obtain ⟨l,w,zl,lt',tt,swap,pay,miss⟩ := D.missing F top
  have L := F.toTwoLow
  have xt : x ∈ O t := by rw [tt];simp
  have oldM := D.defer.resolve_left (F.tu xt)
  have strict : ∃ i, value v i (O i) < value v i (Ticket O t g l) := by
    by_contra no
    exact miss (fun i => (le_of_not_gt (fun e => no ⟨i,e⟩)).trans (D.state.rise i))
  have each : ∀ q ∈ O t, q = z ∨ q = l ∨ q = w := by
    intro q hq
    rw [tt,mem_insert,mem_insert,mem_singleton] at hq
    rcases swap with ⟨xz,yl⟩|⟨xl,yz⟩
    · rwa [xz,yl] at hq
    rw [xl,yz] at hq;tauto
  have reach : ∃ i, Home v O m i ∧ value v i (O i) < value v i (Ticket O t g l) := by
    rcases pick with no|all
    · by_contra off
      have away (i q) (qt : q ∈ O t)
          (buy : value v i (O i) < value v i (Ticket O t g q)) : ¬ Home v O m i := by
        rcases each q qt with eq|eq|eq
        · rw [eq] at buy;exact no i buy
        · rw [eq] at buy;exact fun mi => off ⟨i,mi,buy⟩
        rw [eq] at buy;exact ((pay i).not_gt buy).elim
      have vacant := L.one_vacancy D.state F.ap D.fan.xy xt D.fan.yt away F.mixed
      have notz : ¬ Whole v O (Ticket O t g z) := by
        obtain ⟨i,bid⟩ := F.strict
        exact fun all => (all i).not_gt bid
      have notl : ¬ Whole v O (Ticket O t g l) :=
        fun all => miss (all.up D.state.rise)
      rcases swap with ⟨xz,yl⟩|⟨xl,yz⟩
      · rw [xz,yl] at vacant;exact vacant.elim notz notl
      rw [xl,yz] at vacant;exact vacant.elim notl notz
    exact all l lt' strict
  obtain ⟨G',B,τ,Y⟩ := F.repeat_at lt' strict
  obtain ⟨V,ρ,next,mu,tz,tl,keep⟩ := L.transplant F.mixed F.outside F.ap zl F.zt lt'
    swap D.state F.strict reach oldM D.ticket Y.state Y.ticket
  have new : PFrame v O p t m h u g z a b x y R V ρ :=
    ⟨next,D.fan,D.yhome,D.hhome,D.seen,tz,
      (fun q hq => keep _ (D.arm q hq) (G'.all_b Y hq)),
      keep _ D.bg (G'.begin_sweep Y).bg,.inr mu⟩
  apply new.full_stop F
  intro q hq
  rcases each q hq with eq|eq|eq
  · exact eq ▸ tz
  · exact eq ▸ tl
  exact eq ▸ pay.up next.rise

end PFrame

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem paid_outside (off : ¬ Home v O t m)
    (mixed : ∀ i x, x ∈ O p → value v i {x,u} ≤ value v i (O i)) : False := by
  obtain ⟨z,zt,i,bid,pick⟩ := L.preferred
  obtain ⟨a,b,A,σ,F,D⟩ := L.first_p off mixed zt bid (L.path_for_alt zt mixed bid)
  obtain ⟨_,_,initial⟩ := F.launch_p D
  obtain ⟨_,_,_,_,_,best,_,top⟩ := get_peak
    (show InMotion v O p t m h u g z a b _ from ⟨_,_,_,_,F.begin_sweep initial⟩)
  exact best.impossible (F.flip initial) pick top

theorem inside : Home v O t m :=
  by_contra fun off => L.paid_outside off (CommonOutside.mixed_paid_outside L off)

end TwoLow

#print axioms PFrame.impossible
#print axioms TwoLow.paid_outside
#print axioms TwoLow.inside

end
end EFXNPlusFive.CommonTopMenu
