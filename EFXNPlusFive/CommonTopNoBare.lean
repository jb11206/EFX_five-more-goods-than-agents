import EFXNPlusFive.CommonTopBareMove

/-! Any minimal purchase from a four-pool with two anchors
comes from an anchor, never an exterior source, provided the
retained or the loose pair can fund a second top price. -/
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

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem atom_pair (sub : Q ⊆ C) (two : Q.card = 2) (i : I) :
    Heads v i Q (v i h) := by
  obtain ⟨x,y,_,eq⟩ := card_eq_two.mp two
  rw [eq];exact L.at_high (sub (by rw [eq];simp)) (sub (by rw [eq];simp)) i

theorem short_heads {w : ℝ} (pool : Q ⊆ C) (sub : J ⊆ Q)
    (two : 2 ≤ J.card) (three : J.card ≤ 3)
    (high : v t h ≤ w)
    (pairs : ∀ R ⊆ Q, R.card = 2 → value v t R ≤ w) : Heads v t J w := by
  by_cases eq : J.card = 2
  · exact Heads.raise (L.atom_pair (sub.trans pool) eq t) high
  intro z hz
  exact pairs _ ((erase_subset z J).trans sub) (by rw [card_erase_of_mem hz];omega)

theorem simple_bill (D : Pose v O p t m P H A σ) (S : Parts C P Q H)
    (pp : P.card = 2) (hh : H.card = 2) (guard : Early.Guarded v A J)
    (i : I) : Buys v P J H i (value v i (A i)) := by
  have cap := (L.paid.paid i h L.h_core).trans (D.rise i)
  exact ⟨Heads.raise (L.atom_pair S.swap.core_middle pp i) cap,guard i,
    Heads.raise (L.atom_pair S.core_right hh i) cap⟩

/-- Both P and H are occupied pairs and H covers h at t. If P too
pays h, use the pre-creation count if needed. Otherwise require a
genuine alternative pair in the free labels paying h at t. -/
theorem no_bare_round (D : Pose v O p t m P H A σ)
    (S : Parts C P Q H) (pp : P.card = 2) (hh : H.card = 2)
    (high : v t h ≤ value v t H)
    (other : v t h ≤ value v t P ∨ ∃ R ⊆ Q, R.card = 2 ∧ v t h ≤ value v t R)
    (sub : J ⊆ Q) (two : 2 ≤ J.card) (three : J.card ≤ 3)
    (guard : Early.Guarded v A J)
    (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (act : Slide v O t A B s J) : False := by
  obtain ⟨q,out,eq⟩ := D.aside_mem L.paid src.1 np nm
  have srcq := D.aside_whole src np nm
  rw [eq] at srcq
  have pa := L.atom_pair S.swap.core_middle pp
  have ha := L.atom_pair S.core_right hh
  have no (R : Finset G) (rsub : R ⊆ Q) (rc : R.card = 2)
      (rh : v t h ≤ value v t R) (rq : v t q ≤ value v t R) : False := by
    have caps := L.atom_pair (rsub.trans S.core_middle) rc
    have rg : Early.Guarded v A R := fun i => Heads.raise (caps i)
      ((L.paid.paid i h L.h_core).trans (D.rise i))
    exact L.source_small D (S.into pp.ge rc.ge hh.ge rsub) srcq out
      (L.simple_bill D S pp hh rg) rh rq
      ⟨Heads.raise (pa t) rh,Heads.raise (caps t) rh,Heads.raise (ha t) rh⟩
  have patch := S.into pp.ge two hh.ge sub
  rcases le_total (v t h) (v t q) with hq|qh
  · have jt := L.short_heads S.core_middle sub two three hq
      (fun R rsub rc => le_of_not_gt (fun gt => no R rsub rc (hq.trans gt.le) gt.le))
    exact L.source_large D patch srcq out (L.simple_bill D S pp hh guard) act eq hq
      ⟨Heads.raise (pa t) hq,jt,Heads.raise (ha t) hq⟩
  have jt := L.short_heads S.core_middle sub two three le_rfl
    (fun R rsub rc => le_of_not_gt (fun gt => no R rsub rc gt.le (qh.trans gt.le)))
  rcases other with hp|⟨R,rsub,rc,rh⟩
  · exact L.source_two D patch srcq out act eq pa ha guard
      ⟨hp,Heads.raise jt hp⟩ ⟨high,Heads.raise jt high⟩
  exact no R rsub rc rh (qh.trans rh)

end TwoLow

namespace Pose
variable (D : Pose v O p t m P H A σ)
include D

omit [Fintype G] in
/-- This remount only requires payment from the actual comparison
receipts. An old strict path in the retained cone keeps its
original receipts, so it loses none of those prices. -/
theorem no_current_return (sel : Selected v C rank {p,t,m} O)
    (S : Patch C P Q H) (prices : ∀ i, Buys v P Q H i (value v i (A i)))
    (home : Home v O t k) (want : value v k (O k) ≤ value v k Q)
    (improve : value v k (O k) < value v k Q ∨ ∃ i, value v i (O i) < value v i (A i)) :
    False := by
  let Z := Function.update A t Q
  obtain ⟨R,K⟩ := D.pile sel.paid S
  obtain ⟨τ,path⟩ := route (show Clear (Arrow v O) from sel.clear) home
  have own : Z (τ k) = Q := by simp [Z,path.endslot]
  have gain (i : I) : value v i (A i) ≤ value v i (Z (τ i)) := by
    by_cases ik : i = k
    · rw [ik,own,D.home k home];exact want
    have it : τ i ≠ t := fun e => ik (τ.injective (e.trans path.endslot.symm))
    change value v i (A i) ≤ value v i (Function.update A t Q (τ i))
    rw [Function.update_of_ne it]
    by_cases id' : τ i = i
    · rw [id']
    have arc := (path.loose i ik).resolve_left id'
    have start := (path.along i id').1
    rw [D.home i start,D.home _ (start.tail arc)]
    exact le_of_lt arc
  have all (i) := (D.rise i).trans (gain i)
  have bank : Bank v C (fun i => Z (τ i)) :=
    fun i x hx => (sel.paid.paid i x hx).trans (all i)
  have guards (j : I) : Early.Guarded v A (Z j) :=
    D.reserve sel.paid ⟨fun i => (prices i).1,fun i => (prices i).2.2,
      fun i => (prices i).2.1⟩ j
  have efx : LiteralEFX v (fun i => Z (τ i)) :=
    fun i j x hx => (guards (τ j) i x hx).trans (gain i)
  apply sel.forbid ⟨_,(K.permute τ).paid bank efx⟩ all
  rcases improve with strict|⟨i,strict⟩
  · exact ⟨k,by change value v k (O k) < value v k (Z (τ k)); rw [own];exact strict⟩
  exact ⟨i,strict.trans_le (gain i)⟩

omit [Fintype G] in
theorem current_home (sel : Selected v C rank {p,t,m} O)
    (S : Patch C P Q H) (prices : ∀ i, Buys v P Q H i (value v i (A i))) :
    HomeGuard v O t Q :=
  fun _ hi => le_of_not_gt (fun gt => D.no_current_return sel S prices hi gt.le (.inl gt))

omit [Fintype G] in
theorem strict_home (sel : Selected v C rank {p,t,m} O)
    (S : Patch C P Q H) (prices : ∀ i, Buys v P Q H i (value v i (A i)))
    (changeA : ∃ i, value v i (O i) < value v i (A i)) :
    value v t Q < value v t (O t) :=
  lt_of_not_ge (fun le => D.no_current_return sel S prices (.refl : Home v O t t) le (.inr changeA))

end Pose

#print axioms TwoLow.no_bare_round
#print axioms Pose.no_current_return

end
end EFXNPlusFive.CommonTopMenu
