import EFXNPlusFive.CommonTopInnerBank

/-! [1021] Every four-pool releases a three-good ticket from the only exterior source. The first release supplies the extra price at t. -/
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


namespace InnerFrame
variable (D : InnerFrame v O p t m h g a b y A σ)
include D

theorem other (F : InnerStart v C rank O p t m h u g z a b) :
    v t h ≤ value v t {a,y} ∨ ∃ R ⊆ Loose O t b g y, R.card = 2 ∧ v t h ≤ value v t R := by
  rcases D.funds with high|high
  · exact .inl high
  refine .inr ⟨_,(subset_insert _ _).trans (subset_insert ..),?_,high⟩
  rw [card_erase_of_mem D.yt,F.triple]

theorem offer (F : InnerStart v C rank O p t m h u g z a b) :
    ∃ c ∈ Loose O t b g y, ∃ B s, σ s = p ∧
      Award v O p t m g g (Loose O t b g y) ((Loose O t b g y).erase c) A B σ s := by
  have L := F.toTwoLow
  have S := F.loose_parts D.yt
  have pp := card_pair (F.pt_ne F.ap D.yt)
  have nn := F.trial.nn
  have oth := D.other F
  have fail := L.four_demand D.state S pp F.mc_two D.seen (atom_le nn _ L.at_m)
    (oth.imp_right (by
      rintro ⟨_,sub,_,high⟩;exact high.trans (mono_value nn _ sub)))
  unfold Early.Guarded at fail
  push Not at fail
  obtain ⟨i,c,hc,buy⟩ := fail
  have gq : g ∈ Loose O t b g y := by simp [Loose,Ticket]
  have cg : c ≠ g := by
    intro eq
    rw [eq] at buy
    exact (L.anchored D.state S pp F.mc_two (by simp) L.at_m gq F.want oth
      (F.loose_size D.yt).le i).not_gt buy
  let J := (Loose O t b g y).erase c
  have gj : g ∈ J := mem_erase.mpr ⟨cg.symm,gq⟩
  have bad : ¬ Whole v A J := fun all => (all i).not_gt buy
  have size : J.card = 3 := by unfold J;rw [card_erase_of_mem hc,F.loose_size D.yt]
  have sub : J ⊆ Loose O t b g y := erase_subset ..
  have guard : Early.Guarded v A J := by
    intro j q hq
    have two : (J.erase q).card = 2 := by rw [card_erase_of_mem hq,size]
    obtain ⟨l,w,_,eq⟩ := card_eq_two.mp two
    have small : Loose O t b g y ⊆ insert b (insert g (O t)) :=
      insert_subset_insert b (insert_subset_insert g (erase_subset ..))
    have left := ((erase_subset q J).trans sub).trans small
    rw [eq] at left ⊢
    exact F.team D.state.rise D.arm D.bg (left (by simp)) (left (by simp)) j
  have two : 2 ≤ J.card := by rw [size];decide
  have home := D.state.current_home F.trial.toSelected (S.into pp.ge two F.mc_two.ge sub)
    (L.simple_bill D.state S pp F.mc_two guard)
  obtain ⟨s,_,B,src,_,_,act⟩ := launch D.state.clear (home.at_home D.state.home) bad
  have sp : σ s = p := by_contra (fun np => L.no_bare_round D.state S pp F.mc_two
    (atom_le nn _ L.at_m) oth sub two size.le guard src np (L.no_M_origin D.state src.1) act)
  exact ⟨c,hc,B,s,sp,sub,.inr ⟨size,gj⟩,gj,bad,guard,home,src,.inl sp,act⟩

theorem source_price (F : InnerStart v C rank O p t m h u g z a b) : Whole v A {a,y} := by
  obtain ⟨_,_,_,_,sp,K⟩ := D.offer F
  exact D.home.source D.state.home K.src (D.state.left sp)

end InnerFrame

namespace InnerStart
variable (F : InnerStart v C rank O p t m h u g z a b)
include F

theorem extra (D : PLaunch v O p t m h u g z a b A σ) :
    value v t (Ticket O t g z) < value v t {a,z} := by
  have L := F.toTwoLow
  have nn := F.trial.nn
  have S := ((F.loose_parts F.zt).back
    (show b ∉ Ticket O t g z by simp [Ticket,F.bg,F.not_b])).swap
  have paid := (F.start_frame D).source_price F
  have source : Whole v O {a,b} := by rw [← F.pp];exact F.psource
  have zy : Whole v A {z,b} := by rw [pair_comm];exact D.pair
  have az := F.pt_ne F.ap F.zt
  have bz := F.pt_ne F.bp F.zt
  have guard := Whole.pad nn az paid (source.up D.state.rise) zy
  by_contra! cheap
  obtain ⟨small,large⟩ := F.crossed_price D
  have prices : Heads v t (insert b {a,z}) (value v t (Ticket O t g z)) := by
    apply pad_heads nn (card_pair az) cheap
    intro x hx
    apply le_trans _ cheap
    rcases mem_insert.mp hx with eq|eq
    · rw [eq,pair_price v t F.ab,pair_price v t az]
      exact add_le_add le_rfl small
    rw [mem_singleton.mp eq,pair_comm z b,pair_price v t bz,pair_price v t az]
    exact add_le_add (small.trans large.le) le_rfl
  exact F.trial.no (D.state.finish_menu nn F.paid S (subset_insert ..) (Subset.refl _)
    (fun i => ⟨guard i,guard_up F.guard D.state.rise i,
      guard_up (fun j => F.paid.efx j m) D.state.rise i⟩)
    ⟨prices,covered nn le_rfl,Heads.raise (L.m_bill _) F.thigh⟩)

theorem budget (D : PLaunch v O p t m h u g z a b A σ) :
    v t h + v t h ≤ v t a + value v t (O t) := by
  have high := F.thigh.trans (F.extra D).le
  rw [pair_price v t (F.pt_ne F.ap F.zt)] at high
  rw [F.old_t,← add_assoc]
  exact add_le_add high F.vhigh.le

end InnerStart

#print axioms InnerFrame.offer
#print axioms InnerStart.budget

end
end EFXNPlusFive.CommonTopMenu
