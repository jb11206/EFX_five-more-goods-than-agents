import EFXNPlusFive.CommonTopEconomyOffer

/-! [1034,1063] In a disputed return, an old-paid bare source must fund a genuine old pad. Otherwise the old cone bypasses it. -/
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

theorem unpaid_source (D : Market v O p t m g a b y A σ)
    (tk : Home v O t k) (fund : Sufficient v k h {a,y} (Loose O t b g y))
    (E : Pose v O p t m J (O m) B τ) (S : Parts C J (insert c {a,y}) (O m))
    (card : J.card = 3) (jg : Early.Guarded v O J) (ac : a ≠ c)
    (src : OuterSource v O t B r) (np : τ r ≠ p)
    (step : Slide v O t B N r {a,c}) : ¬ Whole v A (B r) := by
  have U := F.setup
  have nn := F.trial.nn
  have nm := F.toTwoLow.no_M_origin E src.1
  obtain ⟨q,out,old⟩ := E.aside_mem F.paid src.1 np nm
  have ca : c ∉ ({a,y} : Finset G) := by
    have total := parts_size S
    rw [card,F.mc_two,U.eight] at total
    intro yes
    rw [insert_eq_of_mem yes,card_pair (F.ax D.yt)] at total
    omega
  have sub : ({a,c} : Finset G) ⊂ insert c {a,y} := by
    apply ssubset_iff_of_subset pair_into |>.mpr
    exact ⟨y,by simp,by simp [(F.ax D.yt).symm,show y ≠ c from fun e =>
      ca (by rw [← e];simp)]⟩
  have jc : 2 ≤ J.card := by rw [card];decide
  have ay := card_pair (F.ax D.yt)
  have pc := card_pair ac
  have pg := F.pair_guarded (F.pc F.ap) (F.tc D.yt)
  rcases fund with py|⟨Y,ys,yy,high⟩
  · have paid : FundedAt v B k h J (insert c {a,y}) :=
      .inr ⟨_,ssubset_insert ca,ay.ge,guard_up pg E.rise,py⟩
    exact (np (F.active E S jc jg tk paid sub pc.ge
      (U.guard_pair (sub.le.trans S.core_middle) pc E.rise) src step)).elim
  obtain ⟨x,_,stock⟩ := U.choose_stock S jc sub pc.ge
  have qlow := (U.bare_old E stock src out old step pc (guard_up jg E.rise) (.inl jg) k tk).2.2
  have qprice := (atom_le nn k (show q ∈ ({q,x} : Finset G) by simp)).trans (qlow.le.trans high)
  intro paid
  let w := σ.symm (τ r)
  have wr : σ w = τ r := σ.apply_symm_apply _
  have ow : ¬ Home v O t w := fun hw =>
    E.frozen.out src.1 (wr ▸ (D.state.frozen w hw).symm ▸ hw)
  have rw' : A w = B r := by
    rw [D.state.aside (by rw [wr];exact np) (by rw [wr];exact nm),wr,E.aside np nm]
  have start : OuterSource v O t A w :=
    ⟨ow,fun i _ => by rw [rw'];exact paid i⟩
  obtain ⟨_,_,supply⟩ := U.choose_stock (F.loose D.yt) ay.ge ys yy
  exact U.prepad D.state supply start out (rw'.trans old)
    (guard_up pg D.state.rise) (guard_up (F.loose_guard D.yt ys yy) D.state.rise)
    tk high qprice (Heads.raise (F.at_high (F.pc F.ap) (F.tc D.yt) k) high)

theorem return_paid (D : Market v O p t m g a b y A σ)
    (tk : Home v O t k) (fund : Sufficient v k h {a,y} (Loose O t b g y))
    (hc : c ∈ Loose O t b g y) (E : Pose v O p t m J (O m) B τ)
    (S : Parts C J (insert c {a,y}) (O m)) (card : J.card = 3) (jg : Early.Guarded v O J)
    (act : Slide v O t A B s J) (sp : σ s = p) (miss : ¬ Whole v B {a,c})
    (along : HomeGuard v O t {a,c}) :
    ∃ N ρ, Pose v O p t m {a,c} (O m) N ρ ∧ Rise v A N ∧
      ∃ i, value v i (A i) < value v i (N i) := by
  obtain ⟨r,_,N,src,path,bid,step⟩ := launch E.clear (along.at_home E.home) miss
  by_cases rp : τ r = p
  · obtain ⟨ρ,last⟩ := E.shift_left rp step
    obtain ⟨i,gain⟩ := act.improved
    exact ⟨_,_,last,act.better.rise.trans step.better.rise,i,gain.trans_le (step.better.rise i)⟩
  have nm := F.toTwoLow.no_M_origin E src.1
  have ac : a ≠ c := fun eq => (F.loose D.yt).pt a (by simp) (eq ▸ hc)
  have old := F.unpaid_source D tk fund E S card jg ac src rp step
  have patch := (S.into (by rw [card];decide) (card_pair (F.ax D.yt)).ge
    F.mc_two.ge (subset_insert ..)).swap
  obtain ⟨N',move⟩ := D.state.source_bypass F.paid patch act src
    (E.aside_whole src rp nm) old path bid
  obtain ⟨ρ,last⟩ := D.state.shift_left sp move
  exact ⟨_,_,last,move.better.rise,move.improved⟩

end Zone

#print axioms Zone.unpaid_source
#print axioms Zone.return_paid

end
end EFXNPlusFive.CommonTopMenu
