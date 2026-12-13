import EFXNPlusFive.CommonRivalCut
import EFXNPlusFive.CommonRivalSecond

/-! A surviving original exit of the opposite deposited ticket is
outside the present active cone, even when the private starts differ. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0


theorem disjoint_relay :
    ∃ l, InX v O p t l ∧ Walk (XArrow v O A p t) j l ∧
      value v l (A l) < value v l {a,x} ∧ ¬ Walk (XArrow v O A p t) i l := by
  obtain ⟨l,lx,way,bid⟩ := R0.relay
  refine ⟨l,lx,way,bid,?_⟩
  intro reach
  obtain ⟨s,L,d⟩ := R0.cut
  have claim := (bid.trans_le (major_pair R0.trial.nn (R0.hz_ne R0.xt)
    (R0.highest.best l a (R0.pc R0.ap)))).le
  have sub : Alt O t g x ⊆ C :=
    insert_subset R0.spare.mem ((erase_subset ..).trans (R0.paid.active t (by simp)).2)
  have guard := Heads.raise R0.second.m_bound R0.mh
  apply R0.two_x_finish reach claim d.outside d.bare d.free d.path R0.separated'
    R0.live.le d.pay d.cut (R0.tc R0.xt) (R0.pc R0.bp) sub _ _ _ (R0.alt_heads R0.xt) guard
  · intro f
    rw [R0.alt_eq,R0.swap.alt_eq]
    simp only [mem_insert,mem_singleton]
    tauto
  · intro f hf
    have hw : h ≠ w := fun eq => R0.wc (eq ▸ R0.highest.label)
    have xw : x ≠ w := fun eq => R0.wc (eq ▸ R0.tc R0.xt)
    rw [R0.swap.alt_eq]
    rcases mem_insert.mp hf with eq|eq
    · rw [eq];simp [hw,R0.he,R0.toTwoLow.hg,R0.hz_ne R0.zt,R0.hz_ne R0.yt]
    rw [mem_singleton.mp eq]
    simp [xw,(R0.distinct_pt R0.bp R0.xt).symm,R0.distinct_tg R0.xt,R0.zx.symm,R0.xy]
  · have bg : b ≠ g := fun eq => R0.spare.free p (eq ▸ R0.bp)
    rw [R0.swap.alt_eq]
    simp [bg,R0.distinct_pt R0.bp R0.zt,R0.distinct_pt R0.bp R0.yt]

end Rivals
#print axioms Rivals.disjoint_relay
end
end EFXNPlusFive.CommonTopMenu
