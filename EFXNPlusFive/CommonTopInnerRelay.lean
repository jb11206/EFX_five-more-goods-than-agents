import EFXNPlusFive.CommonTopInnerOffer

/-! [1021] A retained-pair relay. No whole price on the other active is available or used. -/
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

structure InnerRelay (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (h x y c : G) (P J : Finset G)
    (A B : I → Finset G) (σ : Equiv.Perm I) (s : I) : Prop where
  pre : Pose v O p t m {x,y} P A σ
  parts : Parts C {x,y} (insert c J) P
  xy : x ≠ y
  xc : x ≠ c
  fresh : c ∉ J
  pp : P.card = 2
  jj : J.card = 3
  guard : Early.Guarded v A J
  oldS : HomeGuard v O t {x,y}
  first : OuterSource v O t A s
  index : σ s = p
  move : Slide v O t A B s J
  paid : Whole v A {y,c}
  menu : v t h ≤ max (value v t (insert c {x,y})) (value v t J)
  funds : v t h ≤ value v t {x,y} ∨
    ∃ Y ⊆ insert c J, Y.card = 2 ∧ v t h ≤ value v t Y

namespace InnerRelay
variable (D : InnerRelay v C O p t m h x y c P J A B σ s)
include D

omit [Fintype G] [Fintype I] in
theorem pre_patch : Patch C {x,y} J P :=
  D.parts.into (card_pair D.xy).ge (by rw [D.jj];decide) D.pp.ge (subset_insert ..)

omit [Fintype G] [Fintype I] in
theorem source_price : Whole v A {x,y} :=
  D.oldS.source D.pre.home D.first (D.pre.left D.index)

theorem unpaid (L : TwoLow v C rank O p t m h u g) : ¬ Whole v A {x,c} := by
  intro ac
  exact L.pad_menu D.pre D.parts D.fresh D.pp D.index D.move
    (Whole.pad L.trial.nn D.xy D.source_price ac D.paid) D.guard D.menu

theorem old_funding (L : TwoLow v C rank O p t m h u g)
    (source : Whole v A {q}) (out : q ∉ C) (Y : Finset G)
    (sub : Y ⊆ insert c J) (yc : Y.card = 2) (hprice : v t h ≤ value v t Y)
    (qprice : v t q ≤ value v t Y) : False := by
  have old := L.atom_pair D.parts.swap.core_middle (card_pair D.xy)
  have hp := L.atom_pair D.parts.core_right D.pp
  have cap := L.atom_pair (sub.trans D.parts.core_middle) yc
  have yg : Early.Guarded v A Y :=
    fun i => Heads.raise (cap i) ((L.paid.paid i h L.h_core).trans (D.pre.rise i))
  exact L.source_small D.pre (D.parts.into (card_pair D.xy).ge yc.ge D.pp.ge sub) source out
    (L.simple_bill D.pre D.parts (card_pair D.xy) D.pp yg) hprice qprice
    ⟨Heads.raise (old t) hprice,covered L.trial.nn le_rfl,Heads.raise (hp t) hprice⟩

theorem no_paid_bare (L : TwoLow v C rank O p t m h u g)
    (F : Pose v O p t m J P B τ)
    (src : OuterSource v O t B r) (np : τ r ≠ p) (nm : τ r ≠ m)
    (act : Slide v O t B N r {x,c})
    (paid : Whole v A (B r)) : False := by
  obtain ⟨q,out,eq⟩ := F.aside_mem L.paid src.1 np nm
  rw [eq] at paid
  have old := D.old_funding L paid out
  have big : 2 ≤ J.card := by rw [D.jj];decide
  have jt {w : ℝ} := L.short_heads (w := w) D.parts.core_middle (subset_insert c J) big D.jj.le
  have sub : ({x,c} : Finset G) ⊆ insert c {x,y} := pair_into
  have size := card_pair D.xc
  have S := D.parts.back D.fresh
  have jg := guard_up D.guard D.move.better.rise
  have pa := L.atom_pair S.core_right D.pp
  have pg : Early.Guarded v B P :=
    fun i => Heads.raise (pa i) ((L.paid.paid i h L.h_core).trans (F.rise i))
  rcases le_total (v t h) (v t q) with hq|qh
  · have jbill := jt hq (fun Y ys yy => le_of_not_gt (fun gt =>
      old Y ys yy (hq.trans gt.le) gt.le))
    have atom := L.atom_pair (sub.trans S.core_middle) size
    exact L.source_large F (S.into big size.ge D.pp.ge sub)
      (paid.up D.move.better.rise) out
      (fun i => ⟨jg i,Heads.raise (atom i)
        ((L.paid.paid i h L.h_core).trans (F.rise i)),pg i⟩)
      act eq hq ⟨jbill,Heads.raise (atom t) hq,Heads.raise (pa t) hq⟩
  have jbill := jt le_rfl (fun Y ys yy => le_of_not_gt (fun gt =>
    old Y ys yy gt.le (qh.trans gt.le)))
  rcases D.funds with hp|⟨Y,ys,yy,high⟩
  · exact L.no_pair_bare F S big D.pp.ge jg pg (subset_insert ..) (card_pair D.xy)
      hp (Heads.raise jbill hp) (Heads.raise (pa t) hp) sub size src np nm act
  exact old Y ys yy high (qh.trans high)

theorem next_y (L : TwoLow v C rank O p t m h u g) :
    HomeGuard v O t {x,c} ∧ ∃ N τ, Pose v O p t m {x,c} P N τ ∧
      Rise v A N ∧ ∃ i, value v i (A i) < value v i (N i) := by
  obtain ⟨τ,F⟩ := D.pre.shift_left D.index D.move
  have S := D.parts.back D.fresh
  have sub : ({x,c} : Finset G) ⊆ insert c {x,y} := pair_into
  have two := card_pair D.xc
  have patch := S.into (by rw [D.jj];decide) two.ge D.pp.ge sub
  have jg := guard_up D.guard D.move.better.rise
  have aprice := L.atom_pair (sub.trans S.core_middle) two
  have pprice := L.atom_pair S.core_right D.pp
  have hi (i) := (L.paid.paid i h L.h_core).trans (F.rise i)
  have home := F.current_home L.trial.toSelected patch
    (fun i => ⟨jg i,Heads.raise (aprice i) (hi i),Heads.raise (pprice i) (hi i)⟩)
  refine ⟨home,?_⟩
  suffices first : ∃ N, Slide v O t A N s {x,c} ∨
      (∃ r, τ r = p ∧ Slide v O t B N r {x,c}) by
    obtain ⟨N,old|⟨r,rp,next⟩⟩ := first
    · obtain ⟨ρ,pose⟩ := D.pre.shift_left D.index old
      exact ⟨_,_,pose,old.better.rise,old.improved⟩
    obtain ⟨ρ,pose⟩ := F.shift_left rp next
    obtain ⟨i,gain⟩ := D.move.improved
    exact ⟨_,_,pose,D.move.better.rise.trans next.better.rise,i,
      gain.trans_le (next.better.rise i)⟩
  by_cases now : Whole v B {x,c}
  · obtain ⟨N,move⟩ := D.pre.bypass L.paid D.pre_patch D.move (D.unpaid L) now
    exact ⟨N,.inl move⟩
  obtain ⟨r,k,N,src,path,bid,act⟩ := launch F.clear (home.at_home F.home) now
  by_cases which : τ r = p
  · exact ⟨N,.inr ⟨r,which,act⟩⟩
  have nm := L.no_M_origin F src.1
  have old : ¬ Whole v A (B r) := D.no_paid_bare L F src which nm act
  obtain ⟨N',move⟩ := D.pre.source_bypass L.paid D.pre_patch D.move src
    (F.aside_whole src which nm) old path bid
  exact ⟨N',.inl move⟩

end InnerRelay

#print axioms InnerRelay.no_paid_bare
#print axioms InnerRelay.next_y

end
end EFXNPlusFive.CommonTopMenu
