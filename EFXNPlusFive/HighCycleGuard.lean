import EFXNPlusFive.HighCycleSelect

/-! Reorient a three-single safe pivot when its backward price is
not paid at the reserve. The old selector and actual spares stay fixed. -/
namespace EFXNPlusFive.Homogeneous.ProtectedStop
open Finset Quartet
set_option linter.unusedSectionVars false

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C : Finset G} {ρ i k j r t a w : I} {B : I → Finset G}
  {h c d u b x y f z g : G} {p : I → ℕ}

/-- The witnesses are from the original fixed deck, order and pads. -/
def GuardedSelection (v : I → G → ℝ) (C : Finset G) (h : G) (ρ : I) (B : I → Finset G)
    (c d : G) (p : I → ℕ) : Prop :=
  ∃ i k j u b x y f z, Single.Frame v C ρ B h c d p i k j u b x y f z ∧
    Top v C k h ∧ value v ρ {x,b} < v ρ h

namespace SingleStock
variable (s : SingleStock v C h ρ B c d p i k j u b x y f z)
include s

/-- If the disputed pair reaches the core maximum at the predecessor,
that predecessor must precede both other roots in the selector. -/
theorem earlier (bid : v i h ≤ value v i {x,b}) : p i < p k ∧ p i < p j := by
  obtain ⟨t,e⟩ := s.V
  obtain ⟨w,e'⟩ := s.flip.U
  obtain ⟨A,ok,_,et,ew,weak,_,_,gainK,gainJ⟩ :=
    s.deck.trial3 s.clear s.inr s.knr s.jnr s.inr e.tn e'.tn
      (show Walk (Edge v ρ B) i i from .refl) e.path e'.path
      (Or.inr (e.avoids s.srcI s.ik)) (Or.inr (e'.avoids s.srcI s.ij))
      (Or.inr (e'.avoids s.srcK s.kj)) s.yC s.zC s.yz
      (packet_pair s.xC s.bC s.bx.symm) (packet_pair s.fC s.deck.pc s.fc)
      (packet_pair s.uC s.deck.pd s.ud) (fun g gc => (s.hi.2 g gc).trans bid)
      (fun g gc => (s.deck.paid t g gc).trans e.req.2.le)
      (fun g gc => (s.deck.paid w g gc).trans e'.req.2.le)
      (by
        intro g
        rw [s.stock,mark_two s.bx.symm,mark_two s.fc,mark_two s.ud]
        omega)
  have hold (r : I) (ri : r ≠ i) : value v r (B r) ≤ value v r (A r) := by
    by_cases rt : r = t
    · rw [rt,et]; exact e.req.2.le
    by_cases rw : r = w
    · rw [rw,ew]; exact e'.req.2.le
    exact weak _ ri rt rw
  have force (a : I) (ia : i ≠ a) (gain : value v a (B a) < value v a (A a)) :
      p i < p a := by
    by_contra! bad
    exact s.opt.earlier ok (lt_of_le_of_ne bad (fun he => ia (s.pr.inj he.symm))) hold gain
  exact ⟨force _ s.ik (gainK s.ik.symm (e.paired_distinct s.srcK).symm
    (e'.paired_distinct s.srcK).symm),force _ s.ij (gainJ s.ij.symm
    (e.paired_distinct s.srcJ).symm (e'.paired_distinct s.srcJ).symm)⟩

theorem later_guard (sel : Single.Frame v C ρ B h c d p i k j u b x y f z)
    (later : p k < p i ∨ p j < p i) : value v ρ {x,b} < v ρ h := by
  refine sel.guarded (Or.inl ?_)
  have low : value v i {x,b} < v i h := by
    by_contra! bad
    have ord := s.earlier bad
    exact later.elim (lt_asymm ord.1) (lt_asymm ord.2)
  exact low.le.trans (le_add_of_nonneg_right (le_max_of_le_left (s.nn i y)))

/-- At a simultaneous obstruction, the h substitution is made only
at an actual high buyer, never at the arbitrary strict claimant. -/
theorem no_predecessor (sel : Single.Frame v C ρ B h c d p i k j u b x y f z)
    (bad : v ρ h ≤ value v ρ {x,b}) :
    ¬Wanted v ρ B {u,y} ∧ ¬Via v ρ B i {u,z} ∧ ¬Via v ρ B i {f,y} := by
  obtain ⟨t,e⟩ := s.V
  obtain ⟨w,e'⟩ := s.flip.U
  refine ⟨fun win => bad.not_gt (sel.guard win),?_,?_⟩
  · rintro ⟨a,ia,wa⟩
    have cover := bad.trans (v_mono v s.nn ρ
      (show ({x,b} : Finset G) ⊆ {x,y,b} from pair_subset (by simp) (by simp)))
    apply s.no
    refine s.deck.fill3 s.nn s.clear s.inr s.knr s.jnr
      (walk_away ia s.inr) e.tn e'.tn ia e.path e'.path
      (Or.inr (e.avoids s.srcI s.ik)) (Or.inr (e'.avoids s.srcI s.ij))
      (Or.inr (e'.avoids s.srcK s.kj)) cover wa.le e.req.2.le (e'.h_pad s.deck.flip).le
      ?_ (sel.paidT.reserve s.nn)
      (s.deck.safe_pair cover s.uC s.zC s.uz)
      (s.deck.safe_pair cover s.fC s.deck.pc s.fc)
      (s.deck.safe_pair cover s.deck.peak.1 s.deck.pd s.deck.flip.ch.symm)
    intro g
    rw [sel.frame_stock,mark_three s.xy s.bx.symm s.by'.symm,mark_two s.uz,
      mark_two s.fc,mark_two s.deck.flip.ch.symm]
    omega
  · rintro ⟨a,ia,wa⟩
    have cover := bad.trans (v_mono v s.nn ρ
      (show ({x,b} : Finset G) ⊆ {x,b,z} from pair_subset (by simp) (by simp)))
    apply s.no
    refine s.deck.fill3 s.nn s.clear s.inr s.knr s.jnr
      (walk_away ia s.inr) e.tn e'.tn ia e.path e'.path
      (Or.inr (e.avoids s.srcI s.ik)) (Or.inr (e'.avoids s.srcI s.ij))
      (Or.inr (e'.avoids s.srcK s.kj)) cover wa.le (e.h_pad s.deck).le e'.req.2.le
      ?_ sel.safeS
      (s.deck.safe_pair cover s.fC s.yC s.yf.symm)
      (s.deck.safe_pair cover s.deck.peak.1 s.deck.pc s.deck.ch.symm)
      (s.deck.safe_pair cover s.uC s.deck.pd s.ud)
    intro g
    rw [sel.frame_stock,mark_three s.bx.symm s.xz s.bz,mark_two s.yf.symm,
      mark_two s.deck.ch.symm,mark_two s.ud]
    omega

theorem reorient (sel : Single.Frame v C ρ B h c d p i k j u b x y f z) :
    GuardedSelection v C h ρ B c d p := by
  by_cases paid : value v ρ {x,b} < v ρ h
  · exact ⟨i,k,j,u,b,x,y,f,z,sel,s.hk,paid⟩
  have bad := le_of_not_gt paid
  have hi : v i h ≤ value v i {x,b} := by
    by_contra! low
    exact paid (sel.guarded (Or.inl
      (low.le.trans (le_add_of_nonneg_right (le_max_of_le_left (s.nn i y))))))
  have early := s.earlier hi
  obtain ⟨nf,ni,nj⟩ := s.no_predecessor sel bad
  by_cases di : Wanted v ρ B {u,z}
  · have entry : Via v ρ B k {u,z} := by
      rcases s.rotate.rotate.back_cases di with own | succ | bare
      · exact (ni own).elim
      · exact succ
      · exact (lt_asymm early.2 (s.rotate.rotate.bare_first bare).1).elim
    have ndj : ¬ Wanted v ρ B {f,y} := by
      intro dj
      rcases s.rotate.back_cases dj with own | succ | bare
      · exact s.rotate.rotate.back_pair own entry
      · exact nj succ
      · exact lt_asymm early.1 (s.rotate.bare_first bare).2
    have better := s.rotate.safe ndj (fun fj => s.rotate.rotate.reciprocal fj di)
    exact ⟨k,j,i,x,y,f,z,u,b,better,s.hj,s.rotate.later_guard better (Or.inr early.1)⟩
  · have better := s.rotate.rotate.safe di nf
    exact ⟨j,i,k,f,z,u,b,x,y,better,s.hi,s.rotate.rotate.later_guard better (Or.inl early.2)⟩

theorem guarded : GuardedSelection v C h ρ B c d p := by
  rcases s.selected with sel|sel|sel
  · exact s.reorient sel
  · exact s.rotate.reorient sel
  · exact s.rotate.rotate.reorient sel

end SingleStock

/-- A genuine singly offered slot: ties are not guessed by naming
a representative; *every* strict offer must use its unique pivot. -/
def Sole (v : I → G → ℝ) (ρ : I) (B : I → Finset G) (c d : G) (i : I) : Prop :=
  ∃ u, ∀ t g, t ≠ ρ → (Request v B c g i t ∨ Request v B d g i t) → g = u

theorem CycleFrame.single_selection (s : CycleFrame v C h ρ B c d p i k j)
    (gen : ∀ r, Function.Injective (value v r)) (hi : Top v C i h)
    (hk : Top v C k h) (hj : Top v C j h)
    (si : Sole v ρ B c d i) (sk : Sole v ρ B c d k) (sj : Sole v ρ B c d j) :
    GuardedSelection v C h ρ B c d p := by
  obtain ⟨u,soleI⟩ := si
  obtain ⟨x,soleK⟩ := sk
  obtain ⟨f,soleJ⟩ := sj
  obtain ⟨_,_,oi⟩ := s.rotate.rotate.offer
  obtain ⟨_,_,ok⟩ := s.offer
  obtain ⟨_,_,oj⟩ := s.rotate.offer
  obtain ⟨b,_,Xi⟩ := named_pair s.first
    (show u ∈ B i from soleI _ _ oi.tn (Or.inl oi.req) ▸ oi.req.1)
  obtain ⟨y,_,Xk⟩ := named_pair s.middle
    (show x ∈ B k from soleK _ _ ok.tn (Or.inl ok.req) ▸ ok.req.1)
  obtain ⟨z,_,Xj⟩ := named_pair s.last
    (show f ∈ B j from soleJ _ _ oj.tn (Or.inl oj.req) ▸ oj.req.1)
  exact SingleStock.guarded (show SingleStock v C h ρ B c d p i k j u b x y f z from
    ⟨s,Xi,Xk,Xj,hi,hk,hj,gen,soleI,soleK,soleJ⟩)

end EFXNPlusFive.Homogeneous.ProtectedStop
