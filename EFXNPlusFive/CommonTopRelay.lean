import EFXNPlusFive.CommonTopPBid

/-! The pre-shift bypass follows actual new strict edges even after
cycle clearing. A changed endpoint already lies in the old cone;
an unchanged endpoint retains its entire physical packet. -/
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


namespace Pose
variable (D : Pose v O p t m P H A σ)
include D

omit [Fintype G] [DecidableEq G] in
theorem through_new (U : PaidThree v C {p,t,m} O) (patch : Patch C P J H)
    (act : Slide v O t A B s J) (seen : Walk (Away v O t A) s r)
    (path : Walk (Away v O t B) r k) : Walk (Away v O t A) s k := by
  induction path with
  | refl => exact seen
  | @tail i j before edge ih =>
    by_cases change : B j = A j
    · have strict := edge.2.2
      change value v i (B i) < value v i (B j) at strict
      rw [change] at strict
      exact ih.tail ⟨edge.1,edge.2.1,(act.better.rise i).trans_lt strict⟩
    exact D.provenance U patch act change

omit [Fintype G] [DecidableEq G] in
theorem source_bypass (U : PaidThree v C {p,t,m} O) (patch : Patch C P J H)
    (act : Slide v O t A B s J) (src : OuterSource v O t B r)
    (paid : Whole v B (B r)) (old : ¬ Whole v A (B r))
    (path : Walk (Away v O t B) r k) (want : value v k (B k) < value v k Y) :
    ∃ N, Slide v O t A N s Y := by
  have first : Walk (Away v O t A) s r := by
    by_cases eq : B r = A r
    · unfold Whole at old
      push Not at old
      obtain ⟨i,hi⟩ := old
      have moved : B i ≠ A i := by
        intro same
        have buy := paid i
        rw [same] at buy
        exact buy.not_gt hi
      have off : ¬ Home v O t i := fun h' =>
        moved (((act.rest D.home) _ h').trans (D.home _ h').symm)
      rw [eq] at hi
      exact (D.provenance U patch act moved).tail ⟨off,src.1,hi⟩
    exact D.provenance U patch act eq
  exact give D.clear (D.through_new U patch act first path) (away_forward src.1 path)
    ((act.better.rise k).trans_lt want)

end Pose

/-- The source at the first slot was x+y. The intact other
slot P is a pair. The entire free set consists of c and J. -/
structure Relay (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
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
  oldP : HomeGuard v O t P
  home : HomeGuard v O t J
  first : OuterSource v O t A s
  index : σ s = p
  move : Slide v O t A B s J
  paid : Whole v A {y,c}
  menu : v t h ≤ max (value v t (insert c {x,y})) (value v t J)
  funds : v t h ≤ value v t {x,y} ∨
    ∃ Y ⊆ insert c J, Y.card = 2 ∧ v t h ≤ value v t Y

namespace Relay
variable (D : Relay v C O p t m h x y c P J A B σ s)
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

theorem post (L : TwoLow v C rank O p t m h u g) (off : ¬ Home v O t m) :
    ∃ τ, Spoke v C O p t m P (insert c {x,y}) J B τ := by
  obtain ⟨τ,next⟩ := D.pre.shift_left D.index D.move
  have np : ¬ Home v O t p := fun tp => (distinct L.paid).1 (L.psource.no_entry tp).symm
  exact ⟨_,next.turn L.paid np off,(D.parts.back D.fresh).reverse,D.pp,
    (by rw [D.jj];decide),guard_up D.guard D.move.better.rise,D.oldP,D.home⟩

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
    (F : Spoke v C O p t m P (insert c {x,y}) J B τ)
    (src : OuterSource v O t B r) (np : τ r ≠ p) (nm : τ r ≠ m)
    (act : Slide v O t B N r {x,c})
    (paid : Whole v A (B r)) : False := by
  obtain ⟨q,out,eq⟩ := F.state.aside_mem L.paid src.1 np nm
  rw [eq] at paid
  have old := D.old_funding L paid out
  have big : 2 ≤ J.card := by rw [D.jj];decide
  have jt {w : ℝ} := L.short_heads (w := w) D.parts.core_middle (subset_insert c J) big D.jj.le
  have sub : ({x,c} : Finset G) ⊆ insert c {x,y} := pair_into
  have size := card_pair D.xc
  rcases le_total (v t h) (v t q) with hq|qh
  · have jbill := jt hq (fun Y ys yy => le_of_not_gt (fun gt =>
      old Y ys yy (hq.trans gt.le) gt.le))
    have u := L.atom_pair (sub.trans F.parts.core_middle) size
    have pa := L.atom_pair F.parts.swap.core_middle D.pp
    exact L.source_large F.state (F.parts.into D.pp.ge size.ge big sub)
      (paid.up D.move.better.rise) out
      (fun i => ⟨F.pguard L i,Heads.raise (u i)
        ((L.paid.paid i h L.h_core).trans (F.state.rise i)),F.jguard i⟩)
      act eq hq ⟨Heads.raise (pa t) hq,Heads.raise (u t) hq,jbill⟩
  have jbill := jt le_rfl (fun Y ys yy => le_of_not_gt (fun gt =>
    old Y ys yy gt.le (qh.trans gt.le)))
  rcases D.funds with hp|⟨Y,ys,yy,high⟩
  · exact F.no_bare L (subset_insert ..) (card_pair D.xy) hp (Heads.raise jbill hp)
      sub size src np nm act
  exact old Y ys yy high (qh.trans high)


theorem fork (L : TwoLow v C rank O p t m h u g) (off : ¬ Home v O t m) :
    ¬ Whole v A {x,c} ∧ HomeGuard v O t {x,c} ∧
    ((∃ N, Slide v O t A N s {x,c}) ∨
      ∃ τ r k, Spoke v C O p t m P (insert c {x,y}) J B τ ∧
        OuterSource v O t B r ∧ (τ r = p ∨ τ r = m) ∧
        Walk (Away v O t B) r k ∧ value v k (B k) < value v k {x,c}) := by
  obtain ⟨τ,F⟩ := D.post L off
  have home := F.ask L pair_into (card_pair D.xc)
  refine ⟨D.unpaid L,home,?_⟩
  by_cases now : Whole v B {x,c}
  · exact .inl (D.pre.bypass L.paid D.pre_patch D.move (D.unpaid L) now)
  obtain ⟨r,k,N,src,path,bid,act⟩ := launch F.state.clear (home.at_home F.state.home) now
  by_cases which : τ r = p ∨ τ r = m
  · exact .inr ⟨τ,r,k,F,src,which,path,bid⟩
  push Not at which
  have old : ¬ Whole v A (B r) := D.no_paid_bare L F src which.1 which.2 act
  exact .inl (D.pre.source_bypass L.paid D.pre_patch D.move src
    (F.state.aside_whole src which.1 which.2) old path bid)

end Relay

#print axioms Pose.source_bypass
#print axioms Relay.no_paid_bare
#print axioms Relay.fork

end
end EFXNPlusFive.CommonTopMenu
