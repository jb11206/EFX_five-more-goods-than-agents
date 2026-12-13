import EFXNPlusFive.CommonInnerMount
import EFXNPlusFive.CommonRetainedBare
import EFXNPlusFive.CommonTrim

/-! Actual bare release forces both original mixed heads low on the
home side. The two projection orientations come from the same slide
and true old labels, and a pre-creation certificate is used for each
potentially newly headed triple. -/
namespace EFXNPlusFive.CommonReach
open Finset Quartet CommonTopRepair CommonJoint CommonTopMenu

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A W V V' : I → Finset G} {C P Q : Finset G}
  {p t m s k : I} {σ : Equiv.Perm I} {z h x c y : G} {rank : I → ℕ}

namespace Setup
variable (a : Setup v C rank O p t m h)
include a

theorem bare_mixed (pose : Pose v O p t m P (O m) A σ)
    (stock : Stock C P Q (O m) x) (pout : ¬ Home v O t p)
    (src : OuterSource v O t A s) (zc : z ∉ C) (old : A s = {z})
    (step : Slide v O t A W s Q)
    (payP : Early.Guarded v A P) (payQ : Early.Guarded v A Q)
    (pr : ProjectionPrior v C P h O t V) (pr' : ProjectionPrior v C Q h O t V')
    (low : ∀ i, Home v O t i → v i z ≤ v i h ∧ value v i P ≤ v i h ∧ value v i Q ≤ v i h)
    (cc : c ∈ C) (yc : y ∈ C) (cy : c ≠ y) (ch : h ≠ c) (yh : h ≠ y)
    (hp : h ∉ P) (hq : h ∉ Q) (yp : y ∉ P) (yq : y ∉ Q)
    (ps : P.card = 2 ∨ P.card = 3) (qs : Q.card = 2 ∨ Q.card = 3)
    (ki : Home v O t k) :
    value v k {c,y} < v k h := by
  have pp := stock.patch.left.2
  have qq := stock.patch.middle.2
  have pq : Disjoint P Q := disjoint_left.mpr stock.patch.pt
  obtain ⟨d,u,dout,uo,ne,retained,changed,_,oz,inv,bare⟩ :=
    pose.mount_bare a.state.paid pout a.inside pp qq pq zc old step
  have floor (i : I) : v i h ≤ value v i (W i) ∧ v i z ≤ value v i (W i) := by
    have rise := step.better.rise i
    exact ⟨((a.cap i).trans (pose.rise i)).trans rise,
      ((a.source_pure pose src stock.patch.left.1 old).2.2 i).trans rise⟩
  have dP (i : I) : Heads v i P (value v i (W i)) :=
    fun e he => (payP i e he).trans (step.better.rise i)
  have dQ (i : I) : Heads v i Q (value v i (W i)) :=
    fun e he => (payQ i e he).trans (step.better.rise i)
  have front : BareDeck v O W V t d u C P Q h z :=
    ⟨dout,uo,ne,retained,changed,pp,qq,pq,zc,oz,inv,bare,
      fun i _ => ⟨(floor i).1,(floor i).2,dP i⟩,step.rest pose.home,pr⟩
  have reverse : BareDeck v O W V' t u d C Q P h z := by
    refine ⟨uo,dout,ne.symm,changed,retained,qq,pp,pq.symm,zc,oz,?_,?_,
      fun i _ => ⟨(floor i).1,(floor i).2,dQ i⟩,step.rest pose.home,pr'⟩
    · simpa only [union_assoc,union_comm Q P] using inv
    exact fun i away iu id' => bare i away id' iu
  exact mixed_pair_of_bare_stop front reverse a.state pout a.inside a.eight a.top.label
    cc yc cy ch yh hp hq yp yq ps qs a.top.best low ki

/-- Eliminate the low-side assumptions by the actual retained-pair
terminal proof. When the new ticket is a triple its pre-creation
prices give the separate comparison; otherwise a pair is already
paid at the old core-atom floor. -/
theorem bare_mixed_checked (pose : Pose v O p t m P (O m) A σ)
    (stock : Stock C P Q (O m) x) (pout : ¬ Home v O t p)
    (src : OuterSource v O t A s) (zc : z ∉ C) (old : A s = {z})
    (step : Slide v O t A W s Q)
    (payP : Early.Guarded v A P) (payQ : Early.Guarded v A Q)
    (oldP : Early.Guarded v O P ∨ ∃ V, Prior v C P h O t V)
    (cc : c ∈ C) (yc : y ∈ C) (cy : c ≠ y) (ch : h ≠ c) (yh : h ≠ y)
    (hp : h ∉ P) (hq : h ∉ Q) (yp : y ∉ P) (yq : y ∉ Q)
    (ki : Home v O t k) : value v k {c,y} < v k h := by
  have cards : (P.card = 2 ∨ Q.card = 2) ∧ (P.card = 2 ∨ P.card = 3) ∧
      (Q.card = 2 ∨ Q.card = 3) := by
    rcases stock.final with z|full
    · exact ⟨Or.inl z.1,Or.inl z.1,Or.inl z.2.1⟩
    have count := parts_size full
    have pc := stock.patch.left.1
    have qc := stock.patch.middle.1
    rw [card_insert_of_notMem stock.middle,a.two,a.eight] at count
    omega
  have same : Rise v O O := fun _ => le_rfl
  have zhead (i : I) : v i z ≤ value v i {z,x} := atom_le a.state.nn _ (by simp)
  rcases cards.1 with pc|qc
  · have first := ProjectionPrior.orig (t:=t) a.state.paid a.top.label
      (a.guard_pair stock.patch.left.2 pc same)
    have second := ProjectionPrior.from_prior (a.prior pose stock pc payQ)
    have low (i : I) (hi : Home v O t i) :
        v i z ≤ v i h ∧ value v i P ≤ v i h ∧ value v i Q ≤ v i h := by
      obtain ⟨pLow,qLow,zLow⟩ := a.bare_new pose stock src zc old step pc payQ i hi
      exact ⟨(zhead i).trans zLow.le,pLow.le,qLow.le⟩
    exact a.bare_mixed pose stock pout src zc old step payP payQ first second low
      cc yc cy ch yh hp hq yp yq cards.2.1 cards.2.2 ki
  · have second := ProjectionPrior.orig (t:=t) a.state.paid a.top.label
      (a.guard_pair stock.patch.middle.2 qc same)
    have low (i : I) (hi : Home v O t i) :
        v i z ≤ v i h ∧ value v i P ≤ v i h ∧ value v i Q ≤ v i h := by
      obtain ⟨pLow,qLow,zLow⟩ := a.bare_old pose stock src zc old step qc payP oldP i hi
      exact ⟨(zhead i).trans zLow.le,pLow.le,qLow.le⟩
    rcases oldP with paid|⟨V,prior⟩
    · let first := ProjectionPrior.orig (t:=t) a.state.paid a.top.label paid
      exact a.bare_mixed pose stock pout src zc old step payP payQ first second low
        cc yc cy ch yh hp hq yp yq cards.2.1 cards.2.2 ki
    exact a.bare_mixed pose stock pout src zc old step payP payQ
      (ProjectionPrior.from_prior prior) second low cc yc cy ch yh
      hp hq yp yq cards.2.1 cards.2.2 ki

end Setup
#print axioms Setup.bare_mixed
#print axioms Setup.bare_mixed_checked
end EFXNPlusFive.CommonReach
