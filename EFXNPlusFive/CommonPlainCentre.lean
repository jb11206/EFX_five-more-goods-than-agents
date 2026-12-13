import EFXNPlusFive.CommonPlainTest

/-! Exterior terminal matching. In the pair case the old prices buy
all occupied core heads. If that pair were not reached, counting
bare representatives would force a bare source in the old graph.
In the triple case use both physical pre/post terminal tests. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s0 : I} {σ τ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}
  {L : (I → Finset G) → Prop}

theorem PlainTest.below (test : PlainTest v C O p t h P Q V) (nn : ∀ i x, 0 ≤ v i x)
    (dear : value v p P ≤ value v p Q) : value v p Q < v p h := by
  apply lt_of_not_ge
  intro high
  apply test.no (Equiv.refl _)
  intro j
  by_cases eq : j = p
  · subst j
    change Can v h P V p p p
    unfold Can
    rw [test.pool]
    exact ⟨high,heads_of_ge nn dear,self_heads nn p Q⟩
  exact test.seats j eq

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem plain_test_reach (hm : Home v O t m)
    (test : PlainTest v C O p t h P Q V) (parts : Parts C P Q (O m))
    (pc : P.card = 2) (seed : ∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j Q) :
    ∃ X, Reach (Can v h P V p) (fun j => ¬ Home v O t j) p X ∧ ∃ i ∈ X, V i = P := by
  let base := s.inside_setup hm
  let L := fun j => ¬ Home v O t j
  have out : L p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
  obtain ⟨X,reach⟩ := create (Can v h P V p) L p out test.seats test.no
  have cheap := base.pair_heads_at parts.swap.core_middle pc
  have comp : Comparison v h C P V p L X L O := by
    refine ⟨s.trial.nn,reach,test.unique,fun _ h' => h',fun i hi _ => reach.region _ hi,?_,
      fun i _ => base.cap i,.inl (fun i _ => Heads.raise (cheap i) (base.cap i))⟩
    intro j hj notC
    have jp : j ≠ p := fun e => notC (by rw [e,test.pool];exact parts.core_middle)
    rcases test.side j (reach.region _ hj) jp with eq|⟨k,y,ko,yc,vy,oy⟩
    · exact (notC (by rw [eq];exact parts.swap.core_middle)).elim
    exact ⟨k,y,ko,by rw [vy];simp,yc,oy⟩
  have touch : ∃ i ∈ X, V i = P := by
    by_contra missed
    have one : ¬ Two V C X := by
      have root (i : I) (hi : i ∈ X) (core : V i ⊆ C) : i = p := by
        by_contra ne
        rcases test.side i (reach.region _ hi) ne with eq|⟨_,y,_,yc,vy,_⟩
        · exact missed ⟨i,hi,eq⟩
        exact yc (core (by rw [vy];simp))
      rintro ⟨i,hi,j,hj,ne,ic,jc⟩
      exact ne ((root i hi ic).trans (root j hj jc).symm)
    obtain ⟨j,jo,above⟩ := seed
    have start : ∃ i ∈ X, i ≠ p :=
      ⟨j,comp.enter jo reach.start (by rwa [test.pool])⟩
    have clear : Clear (OnSide L (Arc v O)) := by
      intro S ne
      obtain ⟨i,hi,src⟩ := s.trial.clear S ne
      exact ⟨i,hi,fun j hj edge => src j hj edge.2.2⟩
    obtain ⟨i,io,src,_,_,y,_,yc,old⟩ := comp.bare_source one start clear
    have source : CommonJoint.Source v O i := by
      intro j
      by_cases off : L j
      · exact src j off
      have home : Home v O t j := of_not_not off
      exact le_of_not_gt (fun edge => io (home.tail edge))
    have active := s.trial.source_active source
    exact yc ((s.paid.active i active).2 (by rw [old];simp))
  exact ⟨X,reach,touch⟩

theorem plain_test_pair (hm : Home v O t m)
    (test : PlainTest v C O p t h P Q V) (parts : Parts C P Q (O m))
    (pc : P.card = 2) (seed : ∃ j, ¬ Home v O t j ∧ value v j (O j) ≤ value v j Q) :
    value v p P < v p h ∧ value v p Q < v p h := by
  have out : ¬ Home v O t p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
  obtain ⟨X,reach,i,hi,eq⟩ := s.plain_test_reach hm test parts pc seed
  constructor
  · apply lt_of_not_ge
    intro high
    exact (reach.pull s.trial.nn out hi (by rwa [eq]) (.inr ⟨i,hi,eq⟩)).2 rfl
  apply lt_of_not_ge
  intro high
  exact (reach.pull s.trial.nn out reach.start (by rwa [test.pool]) (.inr ⟨i,hi,eq⟩)).2 rfl

theorem pair_centre_low (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (d : PlainPair v C O p t m (fun A => A p = {z}) P Q A σ)
    (big : v m h ≤ v m z) (guard : Early.Guarded v A Q)
    (low : ∀ i, Home v O t i → value v i P < v i h ∧ value v i Q < v i h) :
    value v p P < v p h ∧ value v p Q < v p h := by
  have paid := (s.inside_setup hm).guard_pair d.parts.swap.core_middle d.pair d.pose.rise
  obtain ⟨_,test⟩ := s.plain_test hm bad d.pose d.parts (Subset.refl _) d.pair.ge d.keep big paid guard low
  exact s.plain_test_pair hm test d.parts d.pair d.seed

theorem shift_centre_low (hm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (sh : PlainShift v C O p t m h (fun A => A p = {z}) P Q A σ K x B τ)
    (quiet : ∀ k, k ≠ p → v k z ≤ value v k (O k)) (big : v m h ≤ v m z) :
    value v p K < v p h ∧ value v p (insert x P) < v p h := by
  have pa := sh.chosen.parts.complement sh.remain sh.xk
  rcases le_total (value v p K) (value v p (insert x P)) with dear|dear
  · have payK : Early.Guarded v B K := fun j => Heads.raise (sh.before j) (sh.step.better.rise j)
    obtain ⟨_,test⟩ := s.plain_test hm bad sh.pose pa (Subset.refl _) (by rw [sh.triple];decide)
      sh.keep big payK sh.after sh.low
    have lo := test.below s.trial.nn dear
    exact ⟨dear.trans_lt lo,lo⟩
  have prior := sh.prepaid (s.inside_setup hm) (hold_private s.paid quiet)
  obtain ⟨_,test⟩ := s.plain_test hm bad sh.chosen.pose pa.swap (subset_insert x P) sh.chosen.pair.ge
    sh.chosen.keep big prior sh.before (fun i hi => (sh.low i hi).symm)
  have lo := test.below s.trial.nn dear
  exact ⟨lo,dear.trans_lt lo⟩

end TwoLow
end EFXNPlusFive.CommonTopMenu
