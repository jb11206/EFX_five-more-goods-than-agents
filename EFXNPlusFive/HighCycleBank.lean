import EFXNPlusFive.HighCycleGuard
import EFXNPlusFive.SingleDebt

/-! A pair of mates from neighbouring slots is paid at every old
ordinary receipt, independently of the two actual offer colours. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t a w : I} {B : I → Finset G}
  {h c d u b x y f z g : G} {p : I → ℕ}

def Offered (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (c d : G) (k : I) (x : G) : Prop :=
  ∃ t, t ≠ ρ ∧ (Request v B c x k t ∨ Request v B d x k t)

theorem Offered.flip (o : Offered v ρ B c d k x) : Offered v ρ B d c k x := by
  obtain ⟨t,tn,req⟩ := o
  exact ⟨t,tn,req.symm⟩

theorem Offered.member (o : Offered v ρ B c d k x) : x ∈ B k := by
  obtain ⟨_,_,req|req⟩ := o <;> exact req.1

namespace CycleFrame
variable (s : CycleFrame v C h ρ B c d p i k j)
include s

set_option maxHeartbeats 750000 in
theorem opposite_paid (Xi : B i = {u,b}) (Xk : B k = {x,y})
    (au : PhysicalOffer v C h ρ B d j i u w)
    (ax : PhysicalOffer v C h ρ B c i k x a) :
    ∀ t, t ≠ ρ → value v t {b,y} ≤ value v t (B t) := by
  have ub := pair_ne s.first.2.2 Xi
  have xy := pair_ne s.middle.2.2 Xk
  obtain ⟨uc,bc,_,_,_,_,ud,_⟩ := s.deck.pair_info s.first.1 Xi ub
  obtain ⟨xc,yc,_,_,xC,_,_,_⟩ := s.deck.pair_info s.middle.1 Xk xy
  have by' := s.deck.no_cross s.ik (show b ∈ B i by simp [Xi])
    (show y ∈ B k by simp [Xk])
  obtain ⟨f,l,of'⟩ := s.rotate.flip.offer
  obtain ⟨z,fz,Xj⟩ := named_pair s.last of'.req.1
  obtain ⟨fc,zc,_,_,_,_,fd,_⟩ := s.deck.pair_info s.last.1 Xj fz
  intro t tn
  by_contra! win
  obtain ⟨r,rn,rs,rt⟩ := ordinary_origin (s.opt.clear s.deck) tn
  rcases s.deck.form r rn with ⟨q,qc,br⟩|pr
  · have nr (m : I) (ms : PairSource v ρ B m) : r ≠ m := by
      intro he
      have h₂ := ms.2.2
      rw [← he,br,card_singleton] at h₂
      contradiction
    have qu : q ≠ u := fun e => qc (e.symm ▸ uc)
    obtain ⟨cover,guard⟩ := s.deck.bare_budget s.nn (s.opt.clear s.deck) s.no rn rs br uc qu
    apply s.no
    refine s.deck.fill3 s.nn (s.opt.clear s.deck) rn s.first.1 s.middle.1 tn ax.tn of'.tn rt
      ax.path of'.path (Or.inr (fun h => nr _ s.first (ax.only _ rn rs h)))
      (Or.inr (fun h => nr _ s.middle (of'.only _ rn rs h)))
      (Or.inr (of'.avoids s.first s.ik)) cover win.le ax.req.2.le (of'.h_pad s.deck.flip).le
      ?_ guard (s.deck.safe_pair cover bc yc by') (s.deck.safe_pair cover xc s.deck.pc xC)
      (s.deck.safe_pair cover s.deck.peak.1 s.deck.pd s.deck.flip.ch.symm)
    intro g
    rw [br,Xi,Xk,mark_one,mark_two ub,mark_two xy,mark_two qu,
      mark_two by',mark_two xC,mark_two s.deck.flip.ch.symm]
    omega
  rcases s.roots (show PairSource v ρ B r from ⟨rn,rs,pr.1⟩) with hri|hrk|hrj
  · subst r
    obtain ⟨m,l',am⟩ := s.rotate.offer
    obtain ⟨n,mn,Xj'⟩ := named_pair s.last am.req.1
    obtain ⟨mc,nc,_,_,mC,_,_,_⟩ := s.deck.pair_info s.last.1 Xj' mn
    have xn := s.deck.no_cross s.kj ax.req.1 (show n ∈ B j by simp [Xj'])
    refine s.opt.ban3 s.deck s.first.1 s.middle.1 s.last.1 tn am.tn au.tn rt am.path au.path
      (Or.inr (am.avoids s.first s.ik)) (Or.inr (au.avoids s.first s.ij))
      (Or.inr (au.avoids s.middle s.kj)) xc nc xn (packet_pair bc yc by')
      (packet_pair mc s.deck.pc mC) (packet_pair uc s.deck.pd ud) win am.req.2 au.req.2 ?_
    intro g
    rw [Xi,Xk,Xj',mark_two ub,mark_two xy,mark_two mn,mark_two by',mark_two mC,mark_two ud]
    omega
  · subst r
    refine s.opt.ban2 s.deck s.first.1 s.middle.1 ax.tn tn ax.path rt
      (ax.avoids s.middle s.ik.symm) uc s.deck.pd ud (packet_pair xc s.deck.pc xC)
      (packet_pair bc yc by') ax.req.2 win ?_
    intro g
    rw [Xi,Xk,mark_two ub,mark_two xy,mark_two xC,mark_two by']
    omega
  · subst r
    have uz := s.deck.no_cross s.ij au.req.1 (show z ∈ B j by simp [Xj])
    refine s.opt.ban3 s.deck s.first.1 s.middle.1 s.last.1 ax.tn of'.tn tn ax.path of'.path rt
      (Or.inr (of'.avoids s.first s.ik)) (Or.inl (ax.avoids s.last s.ij.symm))
      (Or.inl (of'.avoids s.last s.kj.symm)) uc zc uz (packet_pair xc s.deck.pc xC)
      (packet_pair fc s.deck.pd fd) (packet_pair bc yc by') ax.req.2 of'.req.2 win ?_
    intro g
    rw [Xi,Xk,Xj,mark_two ub,mark_two xy,mark_two fz,mark_two xC,mark_two fd,mark_two by']
    omega

theorem broad (bk : ¬Sole v ρ B c d k) (hx : x ∈ B k) : Offered v ρ B c d k x := by
  obtain ⟨y,_,Xk⟩ := named_pair s.middle hx
  by_contra bad
  apply bk
  refine ⟨y,?_⟩
  intro t g tn req
  have hg : g ∈ B k := req.elim (fun r => r.1) (fun r => r.1)
  rw [Xk,mem_insert,mem_singleton] at hg
  exact hg.resolve_left (fun e => bad ⟨t,tn,e ▸ req⟩)

theorem same_paid (Xi : B i = {u,b}) (Xk : B k = {x,y})
    (au : PhysicalOffer v C h ρ B c j i u w)
    (ax : PhysicalOffer v C h ρ B c i k x a) :
    ∀ t, t ≠ ρ → value v t {b,y} ≤ value v t (B t) :=
  forward_mate_paid s.deck s.opt s.pr s.nn s.no s.hc s.tri s.ik s.ij s.kj
    Xi (Xk.trans (pair_comm x y)) (pair_ne s.first.2.2 Xi) (pair_ne s.middle.2.2 Xk).symm
    ax.tn au.tn ax.path au.path ax.req au.req

theorem cross_paid (Xi : B i = {u,b}) (Xk : B k = {x,y})
    (ou : Offered v ρ B c d i u) (ox : Offered v ρ B c d k x) :
    ∀ t, t ≠ ρ → value v t {b,y} ≤ value v t (B t) := by
  obtain ⟨w,wn,uw⟩ := ou
  obtain ⟨a,an,xa⟩ := ox
  rcases uw with uw|uw <;> rcases xa with xa|xa
  · exact s.same_paid Xi Xk (s.rotate.rotate.witness wn uw) (s.witness an xa)
  · exact s.flip.opposite_paid Xi Xk (s.rotate.rotate.witness wn uw)
      (s.flip.witness an xa)
  · exact s.opposite_paid Xi Xk (s.rotate.rotate.flip.witness wn uw) (s.witness an xa)
  · exact s.flip.same_paid Xi Xk (s.rotate.rotate.flip.witness wn uw)
      (s.flip.witness an xa)

/-- Three complementary offers, two with opposite actual pads,
give an immediate reserve bound on the transversal. -/
theorem transversal (Xi : B i = {u,b}) (Xk : B k = {x,y}) (Xj : B j = {f,z})
    (ou : Offered v ρ B c d i u)
    (ax : PhysicalOffer v C h ρ B c i k x a) (af : PhysicalOffer v C h ρ B d k j f w) :
    value v ρ {y,b,z} < v ρ h := by
  obtain ⟨t,tn,req⟩ := ou
  have au : ∃ e, PhysicalOffer v C h ρ B e j i u t ∧ value v t (B t) < value v t {u,h} := by
    rcases req with req | req
    · have a' := s.rotate.rotate.witness tn req
      exact ⟨c,a',a'.h_arm s.deck⟩
    · have a' := s.rotate.rotate.flip.witness tn req
      exact ⟨d,a',a'.h_arm s.deck.flip⟩
  obtain ⟨e,au,hw⟩ := au
  have ou' : Offered v ρ B c d i u := ⟨t,tn,req⟩
  have ox : Offered v ρ B c d k x := ⟨a,ax.tn,Or.inl ax.req⟩
  have of' : Offered v ρ B c d j f := ⟨w,af.tn,Or.inr af.req⟩
  have ub := pair_ne s.first.2.2 Xi
  have xy := pair_ne s.middle.2.2 Xk
  have fz := pair_ne s.last.2.2 Xj
  obtain ⟨uc,_,uh,_⟩ := s.deck.pair_info s.first.1 Xi ub
  have yb := s.deck.no_cross s.ik.symm (show y ∈ B k by simp [Xk]) (show b ∈ B i by simp [Xi])
  have yz := s.deck.no_cross s.kj (show y ∈ B k by simp [Xk]) (show z ∈ B j by simp [Xj])
  have bz := s.deck.no_cross s.ij (show b ∈ B i by simp [Xi]) (show z ∈ B j by simp [Xj])
  have paid : Single.Paid v ρ B {y,b,z} := fun r rn =>
    three_heads r yb yz bz
      (by rw [pair_comm]; exact s.cross_paid Xi Xk ou' ox r rn)
      (s.rotate.cross_paid Xk Xj ox of' r rn)
      (by rw [pair_comm]; exact s.rotate.rotate.cross_paid Xj Xi of' ou' r rn)
  by_contra! hr
  apply s.no
  refine s.deck.fill3 s.nn (s.opt.clear s.deck) s.first.1 s.middle.1 s.last.1
    ax.tn af.tn tn ax.path af.path au.path (Or.inl (ax.avoids s.middle s.ik.symm))
    (Or.inl (ax.avoids s.last s.ij.symm)) (Or.inl (af.avoids s.last s.kj.symm))
    hr ax.req.2.le af.req.2.le hw.le ?_ (paid.reserve s.nn)
    (s.deck.safe_pair hr (ax.arm s.deck) s.deck.pc (s.deck.apart ax.req.1))
    (s.deck.safe_pair hr (af.arm s.deck.flip) s.deck.pd (s.deck.flip.apart af.req.1))
    (s.deck.safe_pair hr uc s.deck.peak.1 uh)
  intro g
  rw [Xi,Xk,Xj,mark_two ub,mark_two xy,mark_two fz,mark_three yb yz bz,
    mark_two (s.deck.apart ax.req.1),mark_two (s.deck.flip.apart af.req.1),mark_two uh]
  omega

theorem capped_cross (Xi : B i = {u,b}) (Xk : B k = {x,y})
    (ou : Offered v ρ B c d i u) (ox : Offered v ρ B c d k x) :
    value v ρ {y,b} < v ρ h := by
  obtain ⟨a,an,req|req⟩ := ox
  · obtain ⟨f,w,af⟩ := s.rotate.flip.offer
    obtain ⟨z,_,Xj⟩ := named_pair s.last af.req.1
    exact (v_mono v s.nn ρ (pair_subset (by simp) (by simp))).trans_lt
      (s.transversal Xi Xk Xj ou (s.witness an req) af)
  · obtain ⟨f,w,af⟩ := s.rotate.offer
    obtain ⟨z,_,Xj⟩ := named_pair s.last af.req.1
    exact (v_mono v s.nn ρ (pair_subset (by simp) (by simp))).trans_lt
      (s.flip.transversal Xi Xk Xj ou.flip (s.flip.witness an req) af)

end CycleFrame
end EFXNPlusFive.Homogeneous.ProtectedStop
