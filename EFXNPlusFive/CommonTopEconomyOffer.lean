import EFXNPlusFive.CommonTopEconomyFirst

/-! [1034,1063] Full prices on the five-label supply guarantee honest original head payments for every subsequent triple. -/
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

structure Zone (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m : I) (h u g z a b : G) : Prop
    extends OpenAlt v C rank O p t m h u g z a b where
  bank : ∀ l ∈ insert g (O t), Whole v O {b,l}

structure Market (v : I → G → ℝ) (O : I → Finset G)
    (p t m : I) (g a b y : G) (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m {a,y} (O m) A σ
  yt : y ∈ O t
  home : HomeGuard v O t {a,y}
  seen : Seen v O (Loose O t b g y)

def Sufficient (v : I → G → ℝ) (k : I) (h : G) (P Q : Finset G) : Prop :=
  v k h ≤ value v k P ∨ ∃ J ⊂ Q, 2 ≤ J.card ∧ v k h ≤ value v k J

namespace Zone
variable (F : Zone v C rank O p t m h u g z a b)
include F

theorem team (hx : x ∈ insert b (insert g (O t))) (hy : y ∈ insert b (insert g (O t))) :
    Whole v O {x,y} := by
  have L := F.toTwoLow
  have side (l : G) (hl : l ∈ insert b (insert g (O t))) : Whole v O {b,l} := by
    rcases mem_insert.mp hl with e|hl
    · rw [e,insert_eq_of_mem (mem_singleton_self b)]
      exact fun i => by rw [value,sum_singleton];exact L.paid.paid i b (F.pc F.bp)
    exact F.bank l hl
  rcases mem_insert.mp hx with e|hx'
  · rw [e];exact side _ hy
  rcases mem_insert.mp hy with e|hy'
  · rw [e,pair_comm];exact side _ hx
  rcases mem_insert.mp hx' with e|xt
  · rw [e]
    rcases mem_insert.mp hy' with ey|yt
    · rw [ey,insert_eq_of_mem (mem_singleton_self g)]
      exact fun i => by rw [value,sum_singleton];exact L.paid.paid i g L.spare.mem
    rw [pair_comm];exact fun i => F.paid_g i y yt
  rcases mem_insert.mp hy' with e|yt
  · rw [e];exact fun i => F.paid_g i x xt
  exact (show Whole v O (O t) from F.tsource).restrict F.trial.nn
    (insert_subset xt (singleton_subset_iff.mpr yt))

omit [Fintype G] [Fintype I] [DecidableEq I] F in
theorem within_pool (hy : x ∈ Loose O t b g y) : x ∈ insert b (insert g (O t)) :=
  insert_subset_insert b (insert_subset_insert g (erase_subset ..)) hy

theorem loose_guard (yt : y ∈ O t) (sub : J ⊂ Loose O t b g y)
    (jc : 2 ≤ J.card) : Early.Guarded v O J := by
  by_cases pair : J.card = 2
  · exact F.setup.guard_pair (sub.le.trans (F.loose yt).core_middle) pair (fun _ => le_rfl)
  have size := card_lt_card sub
  rw [F.size yt] at size
  intro i x hx
  have two : (J.erase x).card = 2 := by rw [card_erase_of_mem hx];omega
  obtain ⟨l,w,_,eq⟩ := card_eq_two.mp two
  have small := (erase_subset x J).trans sub.le
  rw [eq] at small ⊢
  exact F.team (within_pool (small (by simp))) (within_pool (small (by simp))) i

theorem offer (D : Market v O p t m g a b y A σ) (tk : Home v O t k)
    (fund : Sufficient v k h {a,y} (Loose O t b g y)) :
    ∃ c ∈ Loose O t b g y, ∃ B s, σ s = p ∧
      OuterSource v O t A s ∧ ¬ Whole v A ((Loose O t b g y).erase c) ∧
      Slide v O t A B s ((Loose O t b g y).erase c) := by
  have S := F.loose D.yt
  have pg := F.pair_guarded (F.pc F.ap) (F.tc D.yt)
  have high : FundedAt v A k h {a,y} (Loose O t b g y) := by
    rcases fund with hp|⟨J,sub,jc,price⟩
    · exact .inl hp
    exact .inr ⟨J,sub,jc,guard_up (F.loose_guard D.yt sub jc) D.state.rise,price⟩
  obtain ⟨i,seen⟩ := D.seen
  have fail := F.not_full D.state S pg tk high
    ⟨i,(F.setup.cap i).trans seen,Heads.raise (pg i) seen⟩
  unfold Early.Guarded at fail
  push Not at fail
  obtain ⟨j,c,hc,want⟩ := fail
  have bad : ¬ Whole v A ((Loose O t b g y).erase c) := fun all => (all j).not_gt want
  have sub := erase_ssubset hc
  have few : 2 ≤ ((Loose O t b g y).erase c).card := by
    rw [card_erase_of_mem hc,F.size D.yt];decide
  have pp := (card_pair (F.ax D.yt)).ge
  have guard := F.loose_guard D.yt sub few
  have house := D.state.house F.trial.toSelected
    (S.into pp few F.mc_two.ge sub.le) pg guard (fun i => F.paid.efx i m)
  obtain ⟨s,_,B,src,_,_,act⟩ := launch D.state.clear (house.at_home D.state.home) bad
  have sp := F.active D.state S pp pg tk high sub few (guard_up guard D.state.rise) src act
  exact ⟨c,hc,B,s,sp,src,bad,act⟩

theorem stage0 (E : Pose v O p t m {a,z} (O m) A σ) (home : HomeGuard v O t {a,z}) :
    Market v O p t m g a b z A σ := by
  obtain ⟨i,bid⟩ := F.strict
  exact ⟨E,F.zt,home,i,bid.le.trans (mono_value F.trial.nn _ (subset_insert ..))⟩

theorem counter (E : Market v O p t m g a b z A σ) (tk : Home v O t k)
    (price : v k h ≤ value v k (Alt O t g z)) :
    ∃ w ∈ insert z (O p), value v k (Alt O t g z) < value v k ((insert z (O p)).erase w) := by
  have ok : Sufficient v k h {a,z} (Loose O t b g z) := by
    have fresh : b ∉ Alt O t g z := by simp [Alt,F.bg,F.bt]
    exact .inr ⟨_,ssubset_insert fresh,(by rw [F.alt_three F.zt];decide),price⟩
  obtain ⟨_,_,_,_,slot,src,_,_⟩ := F.offer E tk ok
  have ay := E.home.source E.state.home src (E.state.left slot)
  have pay := F.arm_pay F.pp E.state.rise ay (F.bank z (mem_insert_of_mem F.zt))
  have sub : ({a,z} : Finset G) ⊆ insert z (O p) :=
    insert_subset (mem_insert_of_mem F.ap) (singleton_subset_iff.mpr (mem_insert_self _ _))
  by_contra! paid
  exact E.state.home_chair F.setup (F.parts F.zt).swap sub pay
    (guard_up (F.alt_heads F.zt) E.state.rise) tk price paid

end Zone

#print axioms Zone.offer
#print axioms Zone.counter

end
end EFXNPlusFive.CommonTopMenu
