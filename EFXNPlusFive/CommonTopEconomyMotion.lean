import EFXNPlusFive.CommonTopEconomyBack

/-! [1034,1063] The single-anchor cycle on a common home price row. Pre-creation awards pay all old heads on the moving five-set. -/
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

namespace Zone
variable (F : Zone v C rank O p t m h u g z a b)
include F

theorem update (D : Market v O p t m g a b y A σ)
    (tk : Home v O t k) (fund : Sufficient v k h {a,y} (Loose O t b g y))
    (total : v k h + v k h ≤ value v k (Alt O t g z) + value v k (insert z (O p))) :
    ∃ N c ρ, Market v O p t m g a b c N ρ ∧ Rise v A N ∧
      ∃ i, value v i (A i) < value v i (N i) := by
  obtain ⟨c,hc,B,s,sp,src,bid,act⟩ := F.offer D tk fund
  obtain ⟨τ,E⟩ := D.state.shift_left sp act
  let Q := Loose O t b g y
  let J := Q.erase c
  have new : Parts C J (insert c {a,y}) (O m) := by
    have old : Parts C {a,y} (insert c J) (O m) := by
      unfold J Q;rw [insert_erase hc];exact F.loose D.yt
    exact old.back (notMem_erase _ _)
  have size : J.card = 3 := by unfold J Q;rw [card_erase_of_mem hc,F.size D.yt]
  have jc : 2 ≤ J.card := by rw [size];decide
  have jg := F.loose_guard D.yt (erase_ssubset hc) jc
  have ac : a ≠ c := fun eq => (F.loose D.yt).pt a (by simp) (eq ▸ hc)
  have old : Whole v A {a,y} := D.home.source D.state.home src (D.state.left sp)
  have yc : Whole v O {y,c} := F.team (by simp [D.yt]) (within_pool hc)
  have miss : ¬ Whole v B {a,c} := by
    intro good
    have guard := Whole.pad F.trial.nn (F.ax D.yt) (old.up act.better.rise) good (yc.up E.rise)
    have seed : value v s (O s) ≤ value v s (insert c {a,y}) := by
      have earn := D.state.rise s
      rw [D.state.left sp] at earn
      exact earn.trans (mono_value F.trial.nn _ (subset_insert ..))
    have low := F.setup.full_low E new (guard_up jg E.rise) guard
      ⟨s,(F.setup.cap s).trans seed,Heads.raise (jg s) seed⟩ (.inl jg) k tk
    rw [(F.parts F.zt).exchange new] at total
    exact total.not_gt (add_lt_add low.1 low.2)
  have sub := new.into jc (card_pair ac).ge F.mc_two.ge pair_into
  have ag := F.setup.guard_pair sub.middle.2 (card_pair ac) (fun _ => le_rfl)
  have along := E.house F.trial.toSelected sub jg ag (fun i => F.paid.efx i m)
  have ct : c ∈ O t := by
    rcases mem_insert.mp hc with cb|rest
    · apply False.elim;apply miss;rw [cb,← F.pp]
      exact fun i => (F.psource i).trans (E.rise i)
    rcases mem_insert.mp rest with cg|xt
    · obtain ⟨i,ti,want⟩ := F.want
      rw [cg] at along
      exact ((along i ti).not_gt want).elim
    exact (mem_erase.mp xt).2
  obtain ⟨N,ρ,pose,rise,gain⟩ :=
    F.return_paid D tk fund hc E new size jg act sp miss along
  have smaller : J ⊆ Loose O t b g c := by
    intro x hx
    obtain ⟨ne,some⟩ := mem_erase.mp hx
    rcases mem_insert.mp some with xb|xg
    · simp [Loose,xb]
    rcases mem_insert.mp xg with eq|xt
    · simp [Loose,Ticket,eq]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ne,(mem_erase.mp xt).2⟩))
  exact ⟨N,c,ρ,⟨pose,ct,along,(Seen.new D.state.rise bid).up F.trial.nn smaller⟩,rise,gain⟩

theorem stop (E : Market v O p t m g a b z A σ) (tk : Home v O t k)
    (total : v k h + v k h ≤ value v k (Alt O t g z) + value v k (insert z (O p)))
    (fund : ∀ y ∈ O t, Sufficient v k h {a,y} (Loose O t b g y)) : False := by
  classical
  let V := univ.filter (fun U => ∃ y τ, Market v O p t m g a b y U τ)
  have here : A ∈ V := mem_filter.mpr ⟨mem_univ _,z,σ,E⟩
  obtain ⟨B,hB,top⟩ := exists_max_image V (fun U => ∑ i, value v i (U i)) ⟨A,here⟩
  obtain ⟨_,_,best⟩ := (mem_filter.mp hB).2
  obtain ⟨N,c,τ,next,up,i,gain⟩ := F.update best tk (fund _ best.yt) total
  exact (top N (mem_filter.mpr ⟨mem_univ _,c,τ,next⟩)).not_gt
    (sum_lt_sum (fun j _ => up j) ⟨i,mem_univ _,gain⟩)

end Zone

#print axioms Zone.update
#print axioms Zone.stop

end
end EFXNPlusFive.CommonTopMenu
