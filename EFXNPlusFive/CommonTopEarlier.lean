import EFXNPlusFive.CommonTopRay

/-! Pre-creation rollback for the terminal search. The old active
pairs and newly loose ticket are disjoint at this earlier map;
no simultaneous use of a later pair is assumed. -/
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


open EFXNPlusFive.CommonReach

variable {S : Finset I} {Z : I → Finset G}

/-- The actual map just before a disputed ticket could have been
installed. The other two slots were pairs with their own old
home prices, not hypothetical later receipts. -/
structure Earlier (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (P J H : Finset G) (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m P H A σ
  patch : Patch C P J H
  pp : P.card = 2
  hh : H.card = 2
  homeP : HomeGuard v O t P
  homeH : HomeGuard v O t H
  guard : Early.Guarded v A J

namespace Earlier
variable (D : Earlier v C O p t m P J H A σ)
include D

/- Away shifts can create no new arrow from the old home set
into the away seats: their two active packets have home guards
and all others are unchanged physical singleton packets. -/
omit [Fintype I] [Fintype G] in
theorem sealed_off (U : PaidThree v C {p,t,m} O)
    (hi : Home v O t i) (hj : ¬ Home v O t j) (arrow : CommonJoint.Arc v A i j) :
    False := by
  change value v i (A i) < value v i (A j) at arrow
  rw [D.state.home i hi] at arrow
  by_cases hp : σ j = p
  · rw [D.state.left hp] at arrow
    exact (D.homeP i hi).not_gt arrow
  by_cases hm : σ j = m
  · rw [D.state.right U hm] at arrow
    exact (D.homeH i hi).not_gt arrow
  rw [D.state.aside hp hm] at arrow
  exact D.state.frozen.out hj (hi.tail arrow)

theorem clear (L : TwoLow v C rank O p t m h u g) :
    Clear (OnSide (fun _ => True) (CommonJoint.Arc v A)) := by
  classical
  intro X ne
  let W := X.filter fun i => ¬ Home v O t i
  by_cases there : W.Nonempty
  · obtain ⟨j,hj,src⟩ := D.state.clear W there
    obtain ⟨jx,off⟩ := mem_filter.mp hj
    refine ⟨j,jx,?_⟩
    intro i hi edge
    by_cases home : Home v O t i
    · exact D.sealed_off L.paid home off edge.2.2
    exact src i (mem_filter.mpr ⟨hi,home⟩) ⟨home,off,edge.2.2⟩
  have all (i) (hi : i ∈ X) : A i = O i :=
    D.state.home i (by_contra fun no => there ⟨i,mem_filter.mpr ⟨hi,no⟩⟩)
  obtain ⟨j,hj,src⟩ := L.trial.clear X ne
  refine ⟨j,hj,?_⟩
  intro i hi edge
  apply src i hi
  change value v i (O i) < value v i (O j)
  rw [← all i hi,← all j hj]
  exact edge.2.2

theorem reject (L : TwoLow v C rank O p t m h u g) (high : v t h ≤ value v t J)
    (K : Deck C S Z) (outside : q ∉ C) (hole : Z t = {q})
    (atomic : ∀ j, Z j = J ∨ ∀ i, Heads v i (Z j) (v i h))
    (hold : ∀ i, i ≠ t → v i h ≤ value v i (Z i) ∧ Heads v i J (value v i (Z i)) ∧
      v i q ≤ value v i (Z i))
    (two : ∀ j, Z j ⊆ C → Z j = Y ∨
      (v t h ≤ value v t (Z j) ∧ Heads v t J (value v t (Z j)))) : False := by
  obtain ⟨X,r⟩ := L.bare_reach K outside hole atomic hold
  have comp : Comparison v h C J Z t (fun _ => True) X (fun _ => True) A := by
    refine ⟨L.trial.nn,r,K.unique,fun _ _ => trivial,fun _ _ _ => trivial,?_,
      fun i _ => (L.paid.paid i h L.h_core).trans (D.state.rise i),
      .inl (fun i _ => D.guard i)⟩
    intro j _ no
    obtain ⟨x,hx,bad⟩ := not_subset.mp no
    obtain ⟨i,hi⟩ := D.state.stock L.paid x bad
    exact ⟨i,x,trivial,hx,bad,hi⟩
  have must (j) (hj : j ∈ X) (core : Z j ⊆ C) : Z j = Y := by
    rcases two j core with eq|good
    · exact eq
    exact ((r.pull L.trial.nn (i := t) trivial hj good.1 (.inl good.2)).2 rfl).elim
  obtain ⟨w,hw,cw⟩ := comp.contains_core
  have wt : w ≠ t := fun eq => outside (cw (by rw [eq,hole];simp))
  have stop : ¬ Two Z C X := by
    rintro ⟨j,hj,k,hk,jk,cj,ck⟩
    obtain ⟨x,hx⟩ := K.assigned j
    exact jk (K.unique _ _ x hx (by rw [must k hk ck,← must j hj cj];exact hx))
  obtain ⟨i,_,src,j,hj,x,hx,xc,old⟩ := comp.bare_source stop ⟨w,hw,wt⟩ (D.clear L)
  have cap : v t x ≤ value v t J := by
    by_contra no
    have le := (le_of_not_ge no).trans (atom_le L.trial.nn t hx)
    exact (r.pull L.trial.nn (i := t) trivial hj (high.trans le)
      (.inl (covered L.trial.nn le))).2 rfl
  have source : Whole v A {x} := fun l => by rw [← old];exact src l trivial
  have pa := L.atom_pair D.patch.left.2 D.pp
  have ha := L.atom_pair D.patch.right.2 D.hh
  have bank (i) := (L.paid.paid i h L.h_core).trans (D.state.rise i)
  exact L.source_small D.state D.patch source xc
    (fun i => ⟨Heads.raise (pa i) (bank i),D.guard i,Heads.raise (ha i) (bank i)⟩)
    high cap ⟨Heads.raise (pa t) high,covered L.trial.nn le_rfl,Heads.raise (ha t) high⟩

end Earlier


namespace Spoke
variable (D : Spoke v C O p t m P Q J A σ)
include D

/-- The retained ticket J need not be a pair or cheap at the
current threshold. If J is costly at t, it pays its own heads;
otherwise a genuinely loose pair pays all those heads. -/
theorem prior_no_bare {U V : Finset G}
    (L : TwoLow v C rank O p t m h u g)
    (pre : Earlier v C O p t m U J V N τ)
    (cap : v t h ≤ value v t P) (bill : Heads v t J (value v t P))
    (loose : Y ⊆ Q) (yy : Y.card = 2) (high : v t h ≤ value v t Y)
    (sub : H ⊆ Q) (hh : H.card = 2)
    (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (act : Slide v O t A B s H) : False := by
  rcases le_total (value v t J) (v t h) with low|big
  · exact D.no_bare L loose yy high (covered L.trial.nn (low.trans high)) sub hh src np nm act
  obtain ⟨q,out,eq⟩ := D.state.aside_mem L.paid src.1 np nm
  have source := D.state.aside_whole src np nm
  rw [eq] at source
  obtain ⟨R,K⟩ := D.state.release_pile L.paid (D.parts.into D.pp.ge hh.ge D.jj sub) eq act
  have cases' := D.state.release_cases L.paid out act
  apply pre.reject (Y := H) L big K out (Function.update_self ..)
  · intro j
    rcases cases' j with e|e|e|⟨l,_,e⟩
    · rw [e];exact Or.inr (L.atom_pair D.parts.swap.core_middle D.pp)
    · exact Or.inl e
    · rw [e];exact Or.inr (L.atom_pair (sub.trans D.parts.core_middle) hh)
    rw [e];exact Or.inr (fun i => bare_heads (L.trial.nn i h))
  · intro i it
    rw [Function.update_of_ne it]
    have rise := act.better.rise i
    have payment := source i
    rw [value,sum_singleton] at payment
    exact ⟨((L.paid.paid i h L.h_core).trans (D.state.rise i)).trans rise,
      fun x hx => (D.jguard i x hx).trans rise,payment.trans rise⟩
  intro j hc
  rcases cases' j with e|e|e|⟨l,nc,e⟩
  · rw [e];exact Or.inr ⟨cap,bill⟩
  · rw [e];exact Or.inr ⟨big,covered L.trial.nn le_rfl⟩
  · exact Or.inl e
  exact (nc (hc (by rw [e];simp))).elim

end Spoke

#print axioms Earlier.clear
#print axioms Earlier.reject
#print axioms Spoke.prior_no_bare

end
end EFXNPlusFive.CommonTopMenu
