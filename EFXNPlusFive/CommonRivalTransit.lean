import EFXNPlusFive.CommonRivalCut
import EFXNPlusFive.CommonRivalSecond
import EFXNPlusFive.CommonThreeZ

/-! Paths in the real exterior and the unchanged interior. A strict
request for a first interior label is continued through the actual
interior suffix to the mixed pair. No label is copied as a voucher. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W : I → Finset G} {C P H E Q J R : Finset G} {rank : I → ℕ}
  {h u g a b c e q r z x y w : G} {p t m i j s k d : I} {σ τ : Equiv.Perm I}
variable {V : I → Finset G} {l n o : I} {f L pad : G} {π : Equiv.Perm I}

abbrev Transit (v : I → G → ℝ) (A : I → Finset G) (p t m : I) :=
  OnSide (OffThree p t m) (Arc v A)

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0


theorem x_off (sx : InX v O p t s) : OffThree p t m s :=
  ⟨⟨sx.1,fun eq => sx.2 (eq.symm ▸ R0.inside)⟩,fun eq => sx.2 (by rw [eq])⟩

theorem transit_back (os : OffThree p t m s) (dx : InX v O p t d) (edge : Arc v A s d) :
    InX v O p t s := by
  refine ⟨os.1.1,?_⟩
  intro ts
  rw [Arc,R0.pose.home s ts] at edge
  by_cases dp : σ d = p
  · rw [R0.pose.left dp] at edge
    exact (R0.alt_home R0.zt s ts).not_gt edge
  have away := R0.pose.frozen.out dx.2
  have nm : σ d ≠ m := fun eq => away (eq.symm ▸ R0.inside)
  rw [R0.pose.aside dp nm] at edge
  exact away (ts.tail edge)

theorem transit_clear : Clear (Transit v A p t m) := by
  have inside : Clear (OnSide (InsideY v O t m) (Arc v A)) := by
    intro S ne
    obtain ⟨r,hr,src⟩ := R0.trial.clear S ne
    refine ⟨r,hr,?_⟩
    intro d hd edge
    have bid := edge.2.2
    rw [Arc,R0.pose.home _ edge.1.1,R0.pose.home _ edge.2.1.1] at bid
    exact src _ hd bid
  have out : Clear (OnSide (InX v O p t) (Arc v A)) := by
    intro S ne
    obtain ⟨r,hr,src⟩ := R0.pose.clear S ne
    exact ⟨r,hr,fun d hd edge => src d hd ⟨edge.1.2,edge.2.1.2,edge.2.2⟩⟩
  apply three_clear out inside _ (fun _ _ => R0.transit_back)
  intro l ol
  by_cases tl : Home v O t l
  · exact .inr ⟨tl,ol.2,ol.1.2⟩
  exact .inl ⟨ol.1.1,tl⟩

theorem transit_x (path : Walk (XArrow v O A p t) s l) : Walk (Transit v A p t m) s l := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail ⟨R0.x_off edge.1,R0.x_off edge.2.1,edge.2.2⟩

theorem x_transit (path : Walk (Transit v A p t m) s l) (lx : InX v O p t l) :
    Walk (XArrow v O A p t) s l := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    have prev := R0.transit_back edge.1 lx edge.2.2
    exact (ih prev).tail ⟨prev,lx,edge.2.2⟩

theorem transit_y (path : Walk (YArrow v O t m) s l) : Walk (Transit v A p t m) s l := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    refine ih.tail ⟨R0.y_off edge.1,R0.y_off edge.2.1,?_⟩
    rw [Arc,R0.pose.home _ edge.1.1,R0.pose.home _ edge.2.1.1]
    exact edge.2.2

theorem transit_lead (sx : InX v O p t s) (lead : Leads v O t m a u d)
    (bid : value v s (A s) < value v s (O d)) :
    ∃ l, Walk (Transit v A p t m) s l ∧ value v l (A l) < value v l {a,u} := by
  obtain ⟨yd,l,yl,path,ask⟩ := lead
  have edge : Arc v A s d := by rw [Arc,R0.pose.home d yd.1];exact bid
  exact ⟨l,(R0.transit_y path).head ⟨R0.x_off sx,R0.y_off yd,edge⟩,
    by rwa [R0.pose.home l yl.1]⟩

theorem transit_move (same : ∀ d, d ≠ t → V d = A d) (sx : InX v O p t s)
    (path : Walk (Transit v A p t m) s l) (bid : value v l (A l) ≤ value v l J) :
    ∃ π : Equiv.Perm I, Delivery v V p m s l π J ∧
      switched V π s J t = V t ∧
      ∀ d, InX v O p t d → ¬ Walk (XArrow v O A p t) s d → switched V π s J d = A d := by
  obtain ⟨π,rt⟩ := route R0.transit_clear path
  have off (d) (way : Walk (Transit v A p t m) s d) : OffThree p t m d := by
    induction way with
    | refl => exact R0.x_off sx
    | tail _ ed => exact ed.2.1
  have fp : π p = p := by_contra fun e' => (off _ (rt.along p e').1).1.1 rfl
  have fm : π m = m := by_contra fun e' => (off _ (rt.along m e').1).1.2 rfl
  have ft : π t = t := by_contra fun e' => (off _ (rt.along t e').1).2 rfl
  have ts := (R0.x_off sx).2.symm
  refine ⟨π,⟨fp,fm,rt.endslot,?_,by rwa [same l (off l path).2]⟩,by simp [switched,ft,ts],?_⟩
  · intro d _ ne
    rcases rt.loose d ne with eq | edge
    · rw [eq]
    rw [same _ edge.1.2,same _ edge.2.1.2]
    exact edge.2.2.le
  intro d dx no
  have fix : π d = d := by_contra fun ne => no (R0.x_transit (rt.along d ne).1 dx)
  have ds : d ≠ s := fun eq => no (by rw [eq])
  simp [switched,fix,ds,same d (R0.x_off dx).2]

end Rivals
#print axioms Rivals.transit_lead
#print axioms Rivals.transit_move
end
end EFXNPlusFive.CommonTopMenu
