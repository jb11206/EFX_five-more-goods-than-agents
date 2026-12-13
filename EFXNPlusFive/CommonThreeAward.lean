import EFXNPlusFive.CommonThreePrices
import EFXNPlusFive.CommonThreeArc
import EFXNPlusFive.CommonDepositChoice

/-! [1843]. A request supplied by the internal ticket stays on that side. The same actual route works with either of the two exterior placements. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M U F : Finset G}
  {rank : I → ℕ} {p t m i j k r l d n o : I} {σ τ ρ π : Equiv.Perm I}
  {h u g a b c e x y z q w f pad s α : G}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem start_free (start : Starting v O t m a u d s) : s ∉ C := by
  have od := R0.y_off start.path.1
  obtain ⟨c,cc,old⟩ := R0.paid.bare d (by simp [od.1.1,od.1.2,od.2])
  exact (singleton_inj.mp (old.symm.trans start.held)) ▸ cc

theorem Switch.y_walk (turn : R0.Switch V ρ l) (start : Starting v O t m a u d s)
    (run : Chosen v O d (InsideY v O t m) (fun D => D = {a,u}) {a,u} π)
    (ar : π r = d)
    (path : Walk (OnSide (OffThree p t m) (Arc v (switched V π d {a,u}))) r n) :
    Walk (OnSide (InsideY v O t m) (Arc v (switched V π d {a,u}))) r n := by
  let W := switched V π d {a,u}
  have outside (c) (hx : InX v O p t c) : W c = V c := by
    have cd : c ≠ d := fun eq => hx.2 (eq ▸ start.path.1.1)
    simp [W,switched,run.fixed c (fun h => hx.2 h.1),cd]
  have keep (c) (_ : OffThree p t m c) : value v c (O c) ≤ value v c (W c) :=
    (turn.pose.rise c).trans (y_gain turn.pose.home start.path.1 run.toMount c)
  have back := Switch.no_back R0 turn outside keep
  have yr := run.pre r (by rw [ar];exact start.path.1)
  induction path with
  | refl => exact .refl
  | @tail i j _ edge ih =>
    have yi := OnSide.forward ih yr
    have yt : Home v O t j := by
      by_contra out
      exact (back i j edge.1 ⟨edge.2.1.1.1,out⟩ edge.2.2).2 yi.1
    exact ih.tail ⟨yi,⟨yt,edge.2.1.2,edge.2.1.1.2⟩,edge.2.2⟩

theorem Switch.y_award (turn : R0.Switch V ρ l) (start : Starting v O t m a u d s)
    (run : Chosen v O d (InsideY v O t m) (fun D => D = {a,u}) {a,u} π)
    (ar : π r = d)
    (path : Walk (OnSide (OffThree p t m) (Arc v (switched V π d {a,u}))) r n)
    (bid : value v n (switched V π d {a,u} n) < value v n {h,f})
    (rack : ThreeRack v h D p t m {s,w,h,f,e} W)
    (agree : ∀ i, InsideY v O t m i → W i = switched V π d {a,u} i)
    (hf : f ∈ O t) (he : h ≠ e) (fe : f ≠ e) :
    ∃ W', ThreeRack v h D p t m {s,w,e,a,u} W' ∧ Rise v W W' ∧
      ∀ i, InX v O p t i → W' i = W i := by
  have yr := run.pre r (by rw [ar];exact start.path.1)
  obtain ⟨δ,rt⟩ := route (Starting.clear_y turn.pose.home run) (Switch.y_walk R0 turn start run ar path)
  have fixed (i) (out : ¬ InsideY v O t m i) : δ i = i := by
    by_contra mv
    exact out (OnSide.forward (rt.along i mv).1 yr)
  have fp := fixed p (fun y => R0.outside y.1)
  have fm := fixed m (fun y => y.2.2 rfl)
  have ft := fixed t (fun y => y.2.1 rfl)
  have gain (i) : value v i (W i) ≤ value v i (switched W δ r {h,f} i) := by
    by_cases ins : i = n
    · subst i
      have yn := OnSide.forward (Switch.y_walk R0 turn start run ar path) yr
      rw [agree _ yn]
      simpa only [switched,rt.endslot,ite_true] using bid.le
    have nr : δ i ≠ r := fun eq => ins (δ.injective (eq.trans rt.endslot.symm))
    simp only [switched,ite_eq_right nr]
    rcases rt.loose i ins with eq|edge
    · rw [eq]
    rw [agree i edge.1,agree (δ i) edge.2.1]
    exact le_of_lt edge.2.2
  have fc := R0.tc hf
  have sf := R0.start_free start
  have sh : h ≠ s := fun eq => sf (eq ▸ R0.highest.label)
  have wh : h ≠ w := fun eq => R0.wc (eq ▸ R0.highest.label)
  have ah : h ≠ a := fun eq =>
    (distinct R0.paid).2.1 (R0.paid.unique p m _ R0.ap (eq ▸ R0.toTwoLow.at_m))
  have fs : f ≠ s := fun eq => sf (eq ▸ fc)
  have fw : f ≠ w := fun eq => R0.wc (eq ▸ fc)
  have fa := (R0.distinct_pt R0.ap hf).symm
  have fu : f ≠ u := fun eq =>
    (distinct R0.paid).2.2 (R0.paid.unique t m _ hf (eq.symm ▸ R0.toTwoLow.at_u))
  have here : W r = {a,u} := by rw [agree r yr];simp [switched,ar]
  refine ⟨_,rack.switch (R0.y_off yr) δ fp fm ft _ _ ?_ ?_
    (.inr (.inr ⟨h,f,rfl,fun _ => le_rfl,fun i => R0.highest.best i f fc⟩))
    (fun i _ => gain i),gain,?_⟩
  · intro c;rw [here];simp only [mem_insert,mem_singleton];tauto
  · intro c hc
    rcases mem_insert.mp hc with eq|eq
    · rw [eq];simp [sh,wh,he,ah,R0.toTwoLow.hu]
    rw [mem_singleton.mp eq];simp [fs,fw,fe,fa,fu]
  intro i ix
  have ir : i ≠ r := fun eq => ix.2 (eq ▸ yr.1)
  simp [switched,fixed i (fun y => ix.2 y.1),ir]

end Rivals
#print axioms Rivals.Switch.y_walk
#print axioms Rivals.Switch.y_award
end EFXNPlusFive.CommonTopMenu
