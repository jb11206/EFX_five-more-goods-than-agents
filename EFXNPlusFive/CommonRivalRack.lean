import EFXNPlusFive.CommonRivalReticket
import EFXNPlusFive.CommonDepositBank
import EFXNPlusFive.CommonAltStage

/-! On the real deposited X assignment, seat the original mixed
request along the old t path. The two missing central receipts reserve
exactly h,z,b and the first private label w. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O A B V : I → Finset G} {C J : Finset G} {rank : I → ℕ}
  {h u g a b z x y w q : G} {p t m i j k l r : I} {σ τ : Equiv.Perm I}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem mixed_rack :
    ∃ V, Rack v (fun l => v l h) (Alt O t g z) p m (insert b (insert w {h,z})) V ∧
      (∀ l, InX v O p t l → V l = A l) ∧
      (∀ l, Other p m l → value v l (A l) ≤ value v l (V l)) := by
  have orig := R0.toTwoLow.alt_parts R0.zt
  have three : 2 ≤ (Alt O t g z).card := (R0.alt_three R0.zt).ge.trans' (by decide : 2 ≤ 3)
  have stage := R0.toTwoLow.desk_stage R0.inside R0.pose orig three R0.bare
  have ext : insert w (insert z (O p) ∪ O m) = ({h,u,w,a,b,z} : Finset G) := by
    rw [R0.arms',R0.topPair]
    ext c
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  rw [ext] at stage
  let cone := R0.toTwoLow.desk_cone R0.inside R0.pose three
  have strict : desk v O A p k < value v k {a,u} := by rw [cone.oldPrice k R0.home]; exact R0.offer
  have high := strict.trans_le (major_pair R0.trial.nn R0.toTwoLow.hu
    (R0.highest.best k a ((R0.paid.active p (by simp)).2 R0.ap)))
  obtain ⟨ψ,travel,fixed⟩ := cone.mixed_path stage R0.home high
  have budget (l : I) (ol : Other p m l) :
      Pays v (fun l => v l h) (Alt O t g z) l (desk v O A p l) := by
    rw [desk,ite_eq_right ol.1]
    exact ⟨(R0.paid.paid l h R0.highest.label).trans (R0.pose.rise l),
      heads_of_ge R0.trial.nn (R0.paid_alt l)⟩
  obtain ⟨_,res⟩ := two_mounts stage travel (R0.toTwoLow.alternate_six R0.zt R0.arms' R0.wc) budget
    (fun l => R0.highest.best l u ((R0.paid.active m (by simp)).2 R0.toTwoLow.at_u))
    (fun l => R0.highest.best l a ((R0.paid.active p (by simp)).2 R0.ap)) strict.le
  exact ⟨_,res.rack,fun l lx => unchanged lx fixed,fun l ol => by
    simpa [desk,ol.1] using res.gain l ol⟩

theorem x_delivery
    (same : ∀ l, InX v O p t l → V l = A l)
    (rx : InX v O p t r) (path : Walk (XArrow v O A p t) r l)
    (bid : value v l (A l) ≤ value v l J) :
    ∃ π : Equiv.Perm I, Delivery v V p m r l π J ∧
      (∀ d, ¬ Walk (XArrow v O A p t) r d → switched V π r J d = V d) := by
  have clear : Clear (XArrow v O A p t) := by
    intro S ne
    obtain ⟨d,ds,src⟩ := R0.pose.clear S ne
    exact ⟨d,ds,fun n ns ed => src n ns ⟨ed.1.2,ed.2.1.2,ed.2.2⟩⟩
  obtain ⟨π,rt⟩ := route clear path
  have xtarget : InX v O p t l := by
    induction path with
    | refl => exact rx
    | tail _ e => exact e.2.1
  have xwalker (d : I) (reach : Walk (XArrow v O A p t) r d) : InX v O p t d := by
    induction reach with
    | refl => exact rx
    | tail _ e => exact e.2.1
  have fp : π p = p := by
    by_contra ne
    exact (xwalker _ (rt.along p ne).1).1 rfl
  have fm : π m = m := by
    by_contra ne
    exact (xwalker _ (rt.along m ne).1).2 R0.inside
  refine ⟨π,⟨fp,fm,rt.endslot,?_,?_⟩,?_⟩
  · intro d _ notend
    rcases rt.loose d notend with eq|ed
    · rw [eq]
    rw [same d ed.1,same (π d) ed.2.1]
    exact ed.2.2.le
  · rwa [same l xtarget]
  intro d notg
  have pin : π d = d := by_contra fun e => notg (rt.along d e).1
  have diff : d ≠ r := fun e => notg (e.symm ▸ (.refl : Walk (XArrow v O A p t) r r))
  simp [switched,pin,diff]

end Rivals
#print axioms Rivals.mixed_rack
#print axioms Rivals.x_delivery
end EFXNPlusFive.CommonTopMenu
