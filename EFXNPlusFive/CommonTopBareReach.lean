import EFXNPlusFive.CommonTopCross
import EFXNPlusFive.CommonReachCount

/-! Bare release without an artificial second label. Match the
original singleton q, requiring each row to buy q. A successful
matching leaves an actual bare source and hence completes or gives
four actual paid pairs. A failed matching can use a pre-installation
comparison for the one expensive triple. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


open EFXNPlusFive.CommonReach
open EFXNPlusFive.Early
variable {A B Z : I → Finset G} {S X : Finset I} {Q J : Finset G} {q y : G}

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

/-- No selectedness is needed for a bare-source exit. -/
theorem bare_free (U : PaidThree v C S B) (outside : q ∉ C)
    (pay : ∀ i, v i q ≤ value v i (B i)) : False := by
  obtain ⟨s,hq⟩ := U.outside q outside
  have hs : s ∉ S := fun hs => outside ((U.active _ hs).2 hq)
  obtain ⟨w,_,eq⟩ := U.bare s hs
  rw [eq,mem_singleton] at hq
  have source : CommonJoint.Source v B s := fun i => by
    rw [eq,value,sum_singleton,← hq];exact pay i
  have adm := (deck U).admissible U.efx
  have act : active B = S := by
    ext i
    rw [mem_active]
    refine ⟨fun hi => ?_,fun h' => (U.active i h').1⟩
    by_contra neg
    obtain ⟨x,_,hx⟩ := U.bare i neg
    rw [hx,card_singleton] at hi
    omega
  have ne : (Early.free B).Nonempty := nonempty_iff_ne_empty.mpr
    (fun he => L.trial.no (complete_of_free_empty adm he))
  obtain ⟨x,hx⟩ := ne
  have xc : x ∈ C := by
    by_contra no
    obtain ⟨i,hi⟩ := U.outside x no
    exact mem_free.mp hx i hi
  by_cases single : (Early.free B).card = 1
  · apply L.trial.no
    apply U.bare_exit_of_one_spare L.trial.nn xc (mem_free.mp hx) _ hs source
    intro y hy
    by_contra miss
    have fy : y ∈ Early.free B := mem_free.mpr (fun i hi => miss ⟨i,hi⟩)
    exact hy (card_le_one.mp single.le _ fy _ hx)
  have ac : (active B).card = 3 := by rw [act,U.three]
  have excess := adm.excess_count L.trial.hex
  have pos := card_pos.mpr (show (Early.free B).Nonempty from ⟨_,hx⟩)
  have pairs := adm.tight_pairs L.trial.hex (by omega)
  rw [act] at pairs
  obtain ⟨x,_,A,four⟩ := U.bare_exit_of_three_pairs L.trial.nn pairs xc
    (mem_free.mp hx) hs source
  exact L.trial.no4 ⟨_,_,_,four⟩

/-- The missing extra bill q is itself a reached singleton. Thus
any potential edge paying the smaller threshold can still enter
the set of buyers, possibly through that singleton instead. -/
theorem bare_reach (K : Deck C S Z) (outside : q ∉ C) (hole : Z t = {q})
    (atomic : ∀ j, Z j = J ∨ ∀ i, Heads v i (Z j) (v i h))
    (hold : ∀ i, i ≠ t → v i h ≤ value v i (Z i) ∧ Heads v i J (value v i (Z i)) ∧
      v i q ≤ value v i (Z i)) :
    ∃ X, Reach (Can v h J Z t) (fun _ => True) t X := by
  let Eligible := fun i j => Can v h J Z t i j ∧ v i q ≤ value v i (Z j)
  have own (i) (it : i ≠ t) : Eligible i i := by
    obtain ⟨cap,pay,cost⟩ := hold i it
    exact ⟨⟨cap,pay,by rw [hole];exact bare_heads ((L.trial.nn i h).trans cap)⟩,cost⟩
  have impossible (σ : Equiv.Perm I) (good : ∀ i, Eligible i (σ i)) : False := by
    have bank : Bank v C (fun i => Z (σ i)) :=
      fun i x hx => (L.highest.best i x hx).trans (good i).1.1
    have efx : LiteralEFX v (fun i => Z (σ i)) := by
      intro i j
      change Heads v i (Z (σ j)) (value v i (Z (σ i)))
      rcases atomic (σ j) with eq|cap
      · rw [eq];exact (good i).1.2.1
      exact Heads.raise (cap i) (good i).1.1
    exact L.bare_free ((K.permute σ).paid bank efx) outside (fun i => (good i).2)
  obtain ⟨X,r⟩ := create Eligible (fun _ => True) t trivial own impossible
  refine ⟨X,⟨r.start,r.region,?_⟩,?_⟩
  · intro j hj
    obtain ⟨σ,eq,paid,off⟩ := r.paths j hj
    exact ⟨σ,eq,fun i hi => (paid i hi).1,off⟩
  intro j hj i _ good
  by_cases cap : v i q ≤ value v i (Z j)
  · exact r.closed j hj i trivial ⟨good,cap⟩
  have le : value v i (Z j) ≤ value v i (Z t) := by
    rw [hole];simpa only [value,sum_singleton] using (le_of_not_ge cap)
  exact r.closed t r.start i trivial ⟨⟨good.1.trans le,Heads.raise good.2.1 le,
    Heads.raise good.2.2 le⟩,by rw [hole,value,sum_singleton]⟩

/-- Two paid core slots at the hole suffice. The third slot J need
not have had all its heads paid at O: the comparison before its
creation is used only to establish that a core slot is reached.
Then J itself is reached, so the old comparison handles the count. -/
theorem bare_double (K : Deck C S Z) (outside : q ∉ C) (hole : Z t = {q})
    (atomic : ∀ j, Z j = J ∨ ∀ i, Heads v i (Z j) (v i h))
    (hold : ∀ i, i ≠ t → v i h ≤ value v i (Z i) ∧ Heads v i J (value v i (Z i)) ∧
      v i q ≤ value v i (Z i))
    (two : ∀ j, Z j ⊆ C → Z j = J ∨
      (v t h ≤ value v t (Z j) ∧ Heads v t J (value v t (Z j))))
    (rise : Rise v O A) (prior : Guarded v A J)
    (stock : ∀ x, x ∉ C → ∃ i, A i = {x}) : False := by
  obtain ⟨X,r⟩ := L.bare_reach K outside hole atomic hold
  have comp (V : I → Finset G) (up : Rise v O V) (inventory : ∀ x, x ∉ C → ∃ i, V i = {x})
      (heads : Guarded v V J ∨ ∃ l ∈ X, Z l = J) :
      Comparison v h C J Z t (fun _ => True) X (fun _ => True) V := by
    refine ⟨L.trial.nn,r,K.unique,fun _ _ => trivial,fun _ _ _ => trivial,?_,
      fun i _ => (L.paid.paid i h L.h_core).trans (up i),
      heads.imp_left (fun old i _ => old i)⟩
    intro j _ no
    obtain ⟨x,hx,bad⟩ := not_subset.mp no
    obtain ⟨i,hi⟩ := inventory x bad
    exact ⟨i,x,trivial,hx,bad,hi⟩
  have must (j) (hj : j ∈ X) (core : Z j ⊆ C) : Z j = J := by
    rcases two j core with eq|good
    · exact eq
    exact ((r.pull L.trial.nn (i := t) trivial hj good.1 (.inl good.2)).2 rfl).elim
  obtain ⟨w,hw,cw⟩ := (comp A rise stock (.inl prior)).contains_core
  have wt : w ≠ t := fun eq => outside (cw (by rw [eq,hole];simp))
  have eq := must _ hw cw
  have oldstock (x) (xc : x ∉ C) : ∃ i, O i = {x} := by
    obtain ⟨i,hi⟩ := L.paid.outside x xc
    obtain ⟨a,_,ha⟩ := L.paid.bare i (fun h' => xc ((L.paid.active i h').2 hi))
    rw [ha,mem_singleton] at hi
    exact ⟨i,by rw [ha,hi]⟩
  have stop : ¬ Two Z C X := by
    rintro ⟨j,hj,k,hk,jk,cj,ck⟩
    obtain ⟨x,hx⟩ := K.assigned j
    exact jk (K.unique _ _ x hx (by rw [must k hk ck,← must j hj cj];exact hx))
  have clear : Clear (OnSide (fun _ => True) (CommonJoint.Arc v O)) := by
    intro Y ne
    obtain ⟨i,hi,src⟩ := L.trial.clear Y ne
    exact ⟨i,hi,fun j hj edge => src j hj edge.2.2⟩
  obtain ⟨i,_,src,j,_,x,_,xc,old⟩ :=
    (comp O (fun _ => le_rfl) oldstock (.inr ⟨w,hw,eq⟩)).bare_source stop ⟨w,hw,wt⟩ clear
  have active := L.trial.source_active (r := i) (fun l => src l trivial)
  exact xc ((L.paid.active i active).2 (by rw [old];simp))

end TwoLow

#print axioms TwoLow.bare_free
#print axioms TwoLow.bare_double

end
end EFXNPlusFive.CommonTopMenu
