import EFXNPlusFive.CommonTopMenuExit

/-! The two-anchor and the fixed-b+g rounds share the same
strict-ticket argument, with a different pair of marked labels.
The source of the accepted ticket and the pre-transfer prices are
retained for the next comparison. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {Q J : Finset G} {q y : G} {s : I}

/-- A four-label free pool with two anchor rows. The locked free
label l is g in the main sweep and a in the fixed-b+g sweep. -/
structure Round (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (h u a l : G) (P H Q : Finset G)
    (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m P H A σ
  parts : Parts C P Q H
  pcard : P.card = 2
  hcard : H.card = 2
  four : Q.card = 4
  anchor : a ∈ P
  highest : h ∈ H
  locked : l ∈ Q
  pad : u ∈ Q
  askA : Wants v O t {a,l}
  askH : Wants v O t {h,l}
  phome : HomeGuard v O t P
  hhome : HomeGuard v O t H
  funding : (v t h ≤ value v t P ∧ Seen v O Q) ∨
    (∃ R ⊆ Q.erase u, R.card = 2 ∧ v t h ≤ value v t R)

structure Award (v : I → G → ℝ) (O : I → Finset G) (p t m : I) (u l : G)
    (Q J : Finset G) (A B : I → Finset G) (σ : Equiv.Perm I) (s : I) : Prop where
  inside : J ⊆ Q
  shape : J.card = 2 ∨ (J.card = 3 ∧ u ∈ J)
  locked : l ∈ J
  request : ¬ Whole v A J
  guard : Early.Guarded v A J
  home : HomeGuard v O t J
  src : OuterSource v O t A s
  which : σ s = p ∨ σ s = m
  step : Slide v O t A B s J

namespace Round
variable {l : G} (D : Round v C O p t m h u a l P H Q A σ)
include D

omit [Fintype I] [Fintype G] in
theorem other : v t h ≤ value v t P ∨ ∃ R ⊆ Q, R.card = 2 ∧ v t h ≤ value v t R := by
  rcases D.funding with ⟨hp,_⟩|⟨R,sub,cost,hh⟩
  · exact .inl hp
  exact .inr ⟨R,sub.trans (erase_subset _ _),cost,hh⟩

theorem fails (L : TwoLow v C rank O p t m h u g) : ¬ Early.Guarded v A Q := by
  rcases D.funding with ⟨hp,seen⟩|⟨R,sub,_,price⟩
  · exact L.four_demand D.state D.parts D.pcard D.hcard seen
      (atom_le L.trial.nn _ D.highest) (Or.inl hp)
  have high := price.trans (mono_value L.trial.nn t (sub.trans (erase_subset _ _)))
  intro paid
  have pa := L.atom_pair D.parts.swap.core_middle D.pcard
  have ha := L.atom_pair D.parts.core_right D.hcard
  have cap (i) := L.paid.paid i h L.h_core
  exact L.trial.no (D.state.direct L.trial.nn L.paid D.parts
    (fun i => Heads.raise (pa i) (cap i)) (fun i => Heads.raise (ha i) (cap i))
    paid (Heads.raise (pa t) high) (Heads.raise (ha t) high))

theorem compulsory (L : TwoLow v C rank O p t m h u g)
    (inside : J ⊆ Q) (jc : 2 ≤ J.card) (guard : Early.Guarded v A J)
    (which : σ s = p ∨ σ s = m) (act : Slide v O t A B s J) : l ∈ J := by
  by_contra absent
  have rise := D.state.rise.trans act.better.rise
  have high (i) := (L.paid.paid i h L.h_core).trans (rise i)
  have jp := guard_up guard act.better.rise
  rcases which with sp|sm
  · obtain ⟨τ,new⟩ := D.state.shift_left sp act
    have K := D.parts.anchor D.anchor D.locked inside absent jc D.hcard.ge
    have result := new.current_home L.trial.toSelected K
      (fun i => ⟨jp i,Heads.raise (L.atom_pair K.middle.2
        (card_pair (fun e => D.parts.pt _ D.anchor (e ▸ D.locked))) i) (high i),
        Heads.raise (L.atom_pair D.parts.core_right D.hcard i) (high i)⟩)
    obtain ⟨j,path,strict⟩ := D.askA
    exact result.member j path strict
  obtain ⟨τ,new⟩ := D.state.shift_right L.paid sm act
  have K := (D.parts.reverse.anchor D.highest D.locked inside absent jc D.pcard.ge).reverse
  have result := new.current_home L.trial.toSelected K
    (fun i => ⟨Heads.raise (L.atom_pair D.parts.swap.core_middle D.pcard i) (high i),
      Heads.raise (L.atom_pair K.middle.2
        (card_pair (fun e => D.parts.th _ D.locked (e ▸ D.highest))) i) (high i),jp i⟩)
  obtain ⟨j,path,strict⟩ := D.askH
  exact result.member j path strict

theorem pad_forced (L : TwoLow v C rank O p t m h u g) (msrc : Source v O m)
    (inside : J ⊆ Q) (jc : J.card = 3) (guard : Early.Guarded v A J)
    (src : OuterSource v O t A s) (which : σ s = p ∨ σ s = m)
    (act : Slide v O t A B s J) : u ∈ J := by
  by_contra nu
  have eq : J = Q.erase u := by
    apply eq_of_subset_of_card_le
    · exact fun x hx => mem_erase.mpr ⟨fun e => nu (e ▸ hx),inside hx⟩
    rw [card_erase_of_mem D.pad,D.four,jc]
  have parts : Parts C P (insert u J) H := by rw [eq,insert_erase D.pad];exact D.parts
  rcases which with sp|sm
  · apply L.u_menu msrc D.state parts nu D.pcard D.hcard src sp act D.phome guard
    rcases D.funding with ⟨hp,_⟩|⟨R,sub,_,hh⟩
    · exact Or.inl hp
    exact Or.inr (hh.trans (mono_value L.trial.nn _ (by rwa [eq])))
  have flip := L.swap_pose msrc D.state
  have slot : (σ.trans (Equiv.swap p m)) s = p := by simp [sm]
  exact L.u_menu msrc flip parts.reverse nu D.hcard D.pcard src slot act D.hhome guard
    (Or.inl (atom_le L.trial.nn t D.highest))

/-- A full round, retaining the actual price and source of the
selected request. There are only two shapes, and the triple must
contain both the locked label and u. -/
theorem ticket (L : TwoLow v C rank O p t m h u g) (msrc : Source v O m) :
    ∃ J B s, Award v O p t m u l Q J A B σ s := by
  have fail := D.fails L
  unfold Early.Guarded at fail
  push Not at fail
  obtain ⟨i,x,hx,buy⟩ := fail
  obtain ⟨J,sub,jc,guard,ask⟩ :=
    L.minimal D.state.rise ((erase_subset x Q).trans D.parts.core_middle)
      (fun all => (all i).not_gt buy)
  have inside := sub.trans (erase_subset x Q)
  have small : J.card ≤ 3 := by
    have limit := card_le_card sub
    rw [card_erase_of_mem hx,D.four] at limit
    exact limit
  have patch := D.parts.into D.pcard.ge jc D.hcard.ge inside
  have home := D.state.current_home L.trial.toSelected patch
    (L.simple_bill D.state D.parts D.pcard D.hcard guard)
  obtain ⟨s,k,B,src,_,_,act⟩ := launch D.state.clear (home.at_home D.state.home) ask
  have which : σ s = p ∨ σ s = m := by
    by_contra no
    push Not at no
    exact L.no_bare_round D.state D.parts D.pcard D.hcard
      (atom_le L.trial.nn _ D.highest) D.other inside jc small guard src no.1 no.2 act
  refine ⟨J,B,s,inside,?_,D.compulsory L inside jc guard which act,ask,guard,home,src,which,act⟩
  by_cases two : J.card = 2
  · exact Or.inl two
  have three : J.card = 3 := by omega
  exact Or.inr ⟨three,D.pad_forced L msrc inside three guard src which act⟩

end Round

namespace FirstCross
variable {w : G} (D : FirstCross v C O p t m h u g z a b x y w A σ)
include D

theorem round (F : FiveLow v C rank O p t m h u g) :
    Round v C O p t m h u a g {a,y} {h,x} (insert b {w,g,u}) A σ := by
  have L := F.toTwoLow
  have wt : w ∈ O t := by rw [D.tt];simp
  have bp : b ∈ O p := by rw [D.pp];simp
  have bu : b ≠ u := fun e =>
    (distinct L.paid).2.1 (L.paid.unique p m _ bp (e ▸ L.at_u))
  have wu : w ≠ u := fun e => L.off_u (e ▸ wt)
  have bg : b ≠ g := fun e => L.spare.free p (e ▸ bp)
  have wg : w ≠ g := fun e => L.spare.free t (e ▸ wt)
  have gu : g ≠ u := fun e => L.spare.free m (e ▸ L.at_u)
  refine ⟨D.state,D.physical,card_pair (D.ay L),card_pair (L.not_top D.xt),?_,
    by simp,by simp,by simp,by simp,D.wants,L.buyer,D.yhome,D.hhome,?_⟩
  · rw [card_insert_of_notMem (show b ∉ ({w,g,u} : Finset G) by simp [D.bw L,bg,bu]),
      card_insert_of_notMem (show w ∉ ({g,u} : Finset G) by simp [wg,wu]),card_pair gu]
  rcases D.either_pair F with left|right
  · exact .inl ⟨left,D.seen.up F.trial.nn (subset_insert _ _)⟩
  refine .inr ⟨{b,w},?_,card_pair (D.bw L),right⟩
  intro l hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl <;> simp [bu,wu]

end FirstCross

#print axioms Round.ticket
#print axioms FirstCross.round

end
end EFXNPlusFive.CommonTopMenu
