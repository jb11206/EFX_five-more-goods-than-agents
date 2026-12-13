import EFXNPlusFive.CommonInnerRoute
import EFXNPlusFive.CommonScopedReach

/-! Projection for a real bare release: either of the surviving tickets
can be retained, even when one is a newly headed triple. The full
pre-creation comparison puts back every original bare label. Once the
retained ticket has been reached, its true bundle repairs any older
failure to pay its heads, and the original bare predecessors give the
final contradiction. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I]
variable {v : I → G → ℝ} {O A V : I → Finset G} {t d u : I}
  {C D : Finset G} {h z : G}

structure Projection (v : I → G → ℝ) (O A V : I → Finset G)
    (t d u : I) (C D : Finset G) (h z : G) : Prop where
  nn : ∀ i x, 0 ≤ v i x
  region : ¬ Home v O t d
  own : ∀ i, i ≠ d → Can v h D A d i i
  right : A u = D
  unique : ∀ i j, ¬ Home v O t i → ¬ Home v O t j → ∀ x, x ∈ A i → x ∈ A j → i = j
  only : ∀ j, ¬ Home v O t j → A j ⊆ C → j = u
  oldstock : ∀ j, ¬ Home v O t j → ¬ A j ⊆ C →
    ∃ i q, ¬ Home v O t i ∧ q ∈ A j ∧ q ∉ C ∧ O i = {q}
  preStock : ∀ i q, ¬ Home v O t i → q ∉ C → O i = {q} →
    ∃ j, ¬ Home v O t j ∧ V j = {q}
  oldCap : ∀ i, ¬ Home v O t i → v i h ≤ value v i (O i)
  preCap : ∀ i, ¬ Home v O t i → v i h ≤ value v i (V i)
  prePaid : ∀ i, ¬ Home v O t i → Heads v i D (value v i (V i))
  oldClear : Settled v O t O
  oldNotBareSource : ∀ i q, ¬ Home v O t i → q ∉ C → O i = {q} →
    (∀ l, ¬ Home v O t l → value v l (O i) ≤ value v l (O l)) → False
  released : z ∈ A d
  extLabel : z ∉ C
  extOld : ∃ i, ¬ Home v O t i ∧ O i = {z}

variable [Fintype G]

/-- Original exterior receipts cannot supply a bare source. An
interior bidder would extend the original t path, so the absence of
exterior bids makes this a source for the actual joint selector. -/
theorem old_no_bare {P : Finset I} {rank : I → ℕ} (base : Trial v C rank P O)
    (i : I) (q : G) (away : ¬ Home v O t i) (qc : q ∉ C) (bare : O i = {q})
    (src : ∀ l, ¬ Home v O t l → value v l (O i) ≤ value v l (O l)) : False := by
  have source : Source v O i := by
    intro k
    by_cases home : Home v O t k
    · apply le_of_not_gt
      intro higher
      exact away (Relation.ReflTransGen.tail home higher)
    exact src k home
  exact qc ((base.paid.active i (base.source_active source)).2 (by simp [bare]))

namespace Projection
variable (s : Projection v O A V t d u C D h z)
include s

theorem fill : ∃ τ : Equiv.Perm I, Fixed v O t τ ∧ ∀ i, Can v h D A d i (τ i) := by
  classical
  by_contra no
  let block (i : I) := ¬ Home v O t i
  let edge (i j : I) := Can v h D A d i j ∧ (Home v O t i → j = i)
  have fail (τ : Equiv.Perm I) (ok : ∀ i, edge i (τ i)) : False :=
    no ⟨τ,fun i => (ok i).2,fun i => (ok i).1⟩
  obtain ⟨X,r'⟩ := create edge block d s.region
    (fun i ne => ⟨s.own i ne,fun _ => rfl⟩) fail
  have r : Reach (Can v h D A d) block d X := by
    refine ⟨⟨r'.start,r'.region,?_⟩,?_⟩
    · intro j hj
      obtain ⟨τ,atj,price,fixed⟩ := r'.paths j hj
      exact ⟨τ,atj,fun i ne => (price i ne).1,fixed⟩
    intro j hj i hi price
    exact r'.closed j hj i hi ⟨price,fun h => (hi h).elim⟩
  have cmp : ScopedComparison v h C D A d block X block V := by
    refine ⟨s.nn,r,(fun i hi j hj => s.unique i j (r.region i hi) (r.region j hj)),fun _ => id,fun i hi _ => r.region i hi,?_,
      s.preCap,.inl s.prePaid⟩
    intro j hj out
    obtain ⟨i,a,place,ha,ac,old⟩ := s.oldstock j (r.region j hj) out
    obtain ⟨k,kp,stock⟩ := s.preStock i a place ac old
    exact ⟨k,a,kp,ha,ac,stock⟩
  obtain ⟨j,hj,core⟩ := cmp.contains_core
  have hu : u ∈ X := s.only j (r.region j hj) core ▸ hj
  have small : ¬ Two A C X := by
    rintro ⟨i,hi,j,hj,ne,ci,cj⟩
    exact ne ((s.only i (r.region i hi) ci).trans (s.only j (r.region j hj) cj).symm)
  have old : ScopedComparison v h C D A d block X block O :=
    ⟨s.nn,r,(fun i hi j hj => s.unique i j (r.region i hi) (r.region j hj)),fun _ => id,fun i hi _ => r.region i hi,
      fun j hj out => s.oldstock j (r.region j hj) out,s.oldCap,
      .inr ⟨u,hu,s.right⟩⟩
  obtain ⟨i,hi,iStock⟩ := s.extOld
  have live : ∃ i ∈ X, i ≠ d := ⟨i,old.representative hi r.start s.released iStock⟩
  obtain ⟨i,oi,source,j,hj,z,hz,zc,ze⟩ := old.bare_source small live s.oldClear
  exact s.oldNotBareSource i z oi zc ze source

end Projection
#print axioms old_no_bare
#print axioms Projection.fill
end EFXNPlusFive.CommonTopMenu
