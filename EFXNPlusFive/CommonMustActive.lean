import EFXNPlusFive.CommonInnerMixed
import EFXNPlusFive.CommonInner
import EFXNPlusFive.CommonTrim
import EFXNPlusFive.CommonRetainedFull

/-! An original mixed complaint in the t cone prevents every
proper-head move from a bare source with M retained. In particular
this argument does not need a disputed g+T pair. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem inside_setup (tm : Home v O t m) : Setup v C rank O p t m h :=
  ⟨L.trial,L.highest,tm,by rw [L.topPair,card_pair L.hu]⟩

theorem must_active (tm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (pose : Pose v O p t m P (O m) A σ) (parts : Parts C P Q (O m))
    (pc : 2 ≤ P.card) (pay : Early.Guarded v A P)
    (hist : Early.Guarded v O P ∨ ∃ V, Prior v C P h O t V)
    (sub : J ⊂ Q) (jc : 2 ≤ J.card) (guard : Early.Guarded v A J)
    (src : OuterSource v O t A s) (act : Slide v O t A B s J) : σ s = p := by
  by_contra np
  have nm : σ s ≠ m := fun eq => pose.frozen.out src.1 (eq.symm ▸ tm)
  obtain ⟨z,zc,old⟩ := pose.aside_mem L.paid src.1 np nm
  obtain ⟨_,_,stock⟩ := (L.inside_setup tm).choose_stock parts pc sub jc
  exact bad (L.bare_home_mixed tm pose stock src zc old act pay guard hist)

theorem active_only (tm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (pose : Pose v O p t m P (O m) A σ) (parts : Parts C P Q (O m))
    (pc : 2 ≤ P.card) (pay : Early.Guarded v A P)
    (hist : Early.Guarded v O P ∨ ∃ V, Prior v C P h O t V) :
    Early.Guarded v A Q ∨
      ∃ J k s B, J ⊂ Q ∧ 2 ≤ J.card ∧ Early.Guarded v A J ∧
        ¬ Home v O t k ∧ value v k (A k) < value v k J ∧
        OuterSource v O t A s ∧ Slide v O t A B s J ∧ σ s = p := by
  have S := L.inside_setup tm
  rcases pose.proper_request L.trial.toSelected L.trial.nn pay (S.guard_m pose.rise) tm Q
      parts.core_middle (fun _ sub jc => parts.into pc jc S.two.ge sub) with stop|move
  · exact Or.inl stop
  obtain ⟨J,k,s,B,sub,jc,guard,off,bid,src,act,_⟩ := move
  exact Or.inr ⟨J,k,s,B,sub,jc,guard,off,bid,src,act,
    L.must_active tm bad pose parts pc pay hist sub jc guard src act⟩

/-- For a specified buyer, recover a path to that very row. -/
theorem active_path (tm : Home v O t m) (bad : ¬ HomeMixed v O p t u)
    (pose : Pose v O p t m P (O m) A σ) (parts : Parts C P Q (O m))
    (pc : 2 ≤ P.card) (pay : Early.Guarded v A P)
    (hist : Early.Guarded v O P ∨ ∃ V, Prior v C P h O t V)
    (sub : J ⊂ Q) (jc : 2 ≤ J.card) (guard : Early.Guarded v A J)
    (bid : value v i (A i) < value v i J) :
    ¬ Home v O t i ∧ OuterSource v O t A (σ.symm p) ∧
      Walk (Away v O t A) (σ.symm p) i := by
  have S := L.inside_setup tm
  have off : ¬ Home v O t i := fun ti =>
    (pose.forbid_home_current L.trial.toSelected (parts.into pc jc S.two.ge sub.le)
      pay guard (S.guard_m pose.rise) i ti).not_gt bid
  obtain ⟨j,src,path⟩ := pose.clear.source off
  obtain ⟨B,act⟩ := give pose.clear path off bid
  have jp := L.must_active tm bad pose parts pc pay hist sub jc guard src act
  rw [show σ.symm p = j from σ.symm_apply_eq.mpr jp.symm]
  exact ⟨off,src,path⟩

end TwoLow
#print axioms TwoLow.must_active
#print axioms TwoLow.active_path
end
end EFXNPlusFive.CommonTopMenu
