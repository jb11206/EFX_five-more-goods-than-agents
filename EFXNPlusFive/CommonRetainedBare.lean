import EFXNPlusFive.CommonRetainedFull

/-!
# The exterior singleton release with a retained core pair

The pure receipt at s is promoted by the actual pad x. A paid
permutation therefore has to pay the old pure label z: delete x.
Either core packet may be the one with non-atomic heads.
-/
namespace EFXNPlusFive.CommonReach
open Finset CommonTopMenu CommonTopRepair CommonJoint
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q M D R : Finset G} {O A B F : I → Finset G}
  {h x z : G} {p d m s i k u b : I} {rank : I → ℕ} {σ τ : Equiv.Perm I}

omit [Fintype I] [Fintype G] in
theorem pad_bridge (sd : s ≠ d) (moved : B = Function.update A s Q ∘ τ) (fix : τ d = d) :
    Function.update B d {z,x} = padded A d s Q z x ∘ (τ.trans (Equiv.swap s d)) := by
  funext i
  change Function.update B d {z,x} i = padded A d s Q z x (Equiv.swap s d (τ i))
  by_cases id' : i = d
  · simp [id',fix,padded]
  have td : τ i ≠ d := fun e => id' (τ.injective (e.trans fix.symm))
  rw [Function.update_of_ne id',moved,Function.comp_apply]
  by_cases ts : τ i = s
  · simp [ts,padded,sd.symm]
  rw [Equiv.swap_apply_of_ne_of_ne ts td]
  simp [padded,ts,td]

namespace Setup
variable (a : Setup v C rank O p d m h)
include a

theorem bare_pose (pose : Pose v O p d m P (O m) A σ)
    (stock : Stock C P Q (O m) x) (src : OuterSource v O d A s)
    (zc : z ∉ C) (old : A s = {z}) (step : Slide v O d A B s Q) :
    let Z := Function.update B d ({z,x} : Finset G)
    Ledger (insert z C) Z ∧ ∃ u b, Trident C Z d u m b P (O m) Q := by
  obtain ⟨np,nm,_⟩ := a.source_pure pose src stock.patch.left.1 old
  have sd : s ≠ d := fun e => src.1 (e.symm ▸ (.refl : Home v O d d))
  obtain ⟨τ,pin,moved⟩ := step.route
  dsimp only
  constructor
  · rw [pad_bridge sd moved pin.hole]
    exact (a.ledger pose stock sd zc old).permute _
  have tr := pose.bare_slots a.state.paid sd np nm zc moved pin.hole x
  rw [show σ.symm m = m from (σ.eq_symm_apply.mpr (pose.frozen m a.inside)).symm,
    show τ.symm m = m from (τ.eq_symm_apply.mpr (pin m a.inside)).symm] at tr
  exact ⟨_,_,tr⟩

theorem bare_end (tr : Trident C F d u m b D (O m) R) (card : R.card = 2) (sub : R ⊆ C)
    (l : Ledger (insert z C) F) (pad : F d = {z,x}) (xc : x ∈ C) (zc : z ∉ C)
    (home : ∀ i, Home v O d i → i ≠ d → F i = O i)
    (cap : ∀ i, v i h ≤ value v i (A i))
    (whole : ∀ i, v i z ≤ value v i (A i))
    (old : A s = {z}) (rise : ∀ i, i ≠ d → value v i (A i) ≤ value v i (F i))
    (guard : Early.Guarded v A D) (still : Still v O d A)
    (history : Early.Guarded v O D ∨ ∃ V, Prior v C D h O d V) :
    ∀ k, Home v O d k → value v k D < v k h ∧ value v k R < v k h ∧
      value v k {z,x} < v k h := by
  have sh : Shapes D R (O m) z x F := by
    intro j
    by_cases ju : j = u
    · exact .inl (ju.symm ▸ tr.left)
    by_cases jb : j = b
    · exact .inr (.inl (jb.symm ▸ tr.right))
    by_cases jm : j = m
    · exact .inr (.inr (.inl (jm.symm ▸ tr.middle)))
    by_cases jd : j = d
    · exact .inr (.inr (.inr (.inl (jd.symm ▸ pad))))
    obtain ⟨y,_,he⟩ := tr.other j jd ju jm jb
    exact .inr (.inr (.inr (.inr ⟨y,he⟩)))
  have zx : z ≠ x := fun e => zc (e.symm ▸ xc)
  have nn := a.state.nn
  have no (τ : Equiv.Perm I) (pay : ∀ i, Can v h D F d i (τ i)) : False := by
    apply a.ledger_block (l.permute τ) xc (P:=D) (Q:=R) (fun i => sh (τ i))
    intro i
    obtain ⟨atom,buy,heads⟩ := pay i
    rw [pad] at heads
    have pure := (atom_le nn i (show z ∈ ({z,x} : Finset G).erase x from
      mem_erase.mpr ⟨zx,by simp⟩)).trans (heads x (by simp))
    exact ⟨atom,pure,buy,fun g hg => (a.pair_heads_at sub card i g hg).trans atom⟩
  have r : Retained v C rank O p d m h F D u b := by
    refine ⟨a.state,a.top.label,a.inside,home,?_,l.unique,?_,no,?_,tr.left,?_,history⟩
    · intro i hi
      rw [← still i hi]
      exact guard i
    · intro i ne
      have atom := (cap i).trans (rise i ne)
      refine ⟨atom,fun g hg => (guard i g hg).trans (rise i ne),?_⟩
      rw [pad]
      exact pair_heads nn ((whole i).trans (rise i ne)) ((a.top.best i x xc).trans atom)
    · have more : value v s (A s) ≤ value v s (F d) :=
        mono_value nn s (by rw [old,pad];simp)
      exact ⟨s,(cap s).trans more,fun g hg => (guard s g hg).trans more,self_heads nn _ _⟩
    intro j hj
    rcases tr.core j hj with e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    exact .inr (.inr e)
  intro k hk
  obtain ⟨dl,rl,zl⟩ := r.low k hk
  rw [tr.right] at rl
  rw [pad] at zl
  exact ⟨dl,rl,zl⟩

theorem bare_new (pose : Pose v O p d m P (O m) A σ)
    (stock : Stock C P Q (O m) x) (src : OuterSource v O d A s)
    (zc : z ∉ C) (old : A s = {z}) (step : Slide v O d A B s Q)
    (pc : P.card = 2) (paidQ : Early.Guarded v A Q) :
    ∀ k, Home v O d k → value v k P < v k h ∧ value v k Q < v k h ∧
      value v k {z,x} < v k h := by
  obtain ⟨l,u,b,tr⟩ := a.bare_pose pose stock src zc old step
  have lo := a.bare_end tr.turn.swap pc stock.patch.left.2 l (Function.update_self ..) stock.xc zc
    (fun i hi ne => (Function.update_of_ne ne _ _).trans (step.rest pose.home i hi))
    (fun i => (a.cap i).trans (pose.rise i)) (a.source_pure pose src stock.patch.left.1 old).2.2 old
    (fun i ne => by rw [Function.update_of_ne ne]; exact step.better.rise i)
    paidQ pose.home (.inr ⟨A,a.prior pose stock pc paidQ⟩)
  intro k hk
  obtain ⟨ql,pl,zl⟩ := lo k hk
  exact ⟨pl,ql,zl⟩

theorem bare_old (pose : Pose v O p d m P (O m) A σ)
    (stock : Stock C P Q (O m) x) (src : OuterSource v O d A s)
    (zc : z ∉ C) (old : A s = {z}) (step : Slide v O d A B s Q)
    (qc : Q.card = 2) (paidP : Early.Guarded v A P)
    (history : Early.Guarded v O P ∨ ∃ V, Prior v C P h O d V) :
    ∀ k, Home v O d k → value v k P < v k h ∧ value v k Q < v k h ∧
      value v k {z,x} < v k h := by
  obtain ⟨l,u,b,tr⟩ := a.bare_pose pose stock src zc old step
  exact a.bare_end tr qc stock.patch.middle.2 l (Function.update_self ..) stock.xc zc
    (fun i hi ne => (Function.update_of_ne ne _ _).trans (step.rest pose.home i hi))
    (fun i => (a.cap i).trans (pose.rise i)) (a.source_pure pose src stock.patch.left.1 old).2.2 old
    (fun i ne => by rw [Function.update_of_ne ne]; exact step.better.rise i)
    paidP pose.home history

end Setup
#print axioms Setup.bare_new
#print axioms Setup.bare_old
end EFXNPlusFive.CommonReach
