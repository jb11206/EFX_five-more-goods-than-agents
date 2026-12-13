import EFXNPlusFive.CommonRivalRelay

/-!
# Orienting the two old mixed arms [1231 §2]

The first two deliveries use only the actual exterior paths, not an
already oriented inside claimant. We post the inside b+u request on the
real old path, then assign h+a and the opposite ticket, leaving pad x.
-/

namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A V W B : I → Finset G} {C P Q D R S T K N Y J M : Finset G}
  {rank : I → ℕ} {p t m i j k r l s d n : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f pad : G}

variable {L : G}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g c e k a b z x y w q A B σ τ i j)
include R0

private theorem pre_x_delivery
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

private theorem pre_x_late_delivery (same : ∀ l, InX v O p t l →
      ¬ Walk (XArrow v O A p t) i l → V l = A l)
    (rx : InX v O p t r) (path : Walk (XArrow v O A p t) r l)
    (apart : ¬ Walk (XArrow v O A p t) i l)
    (bid : value v l (A l) ≤ value v l J) :
    ∃ π : Equiv.Perm I, Delivery v V p m r l π J := by
  have clear : Clear (XArrow v O A p t) := by
    intro S ne
    obtain ⟨d,ds,src⟩ := R0.pose.clear S ne
    exact ⟨d,ds,fun n ns ed => src n ns ⟨ed.1.2,ed.2.1.2,ed.2.2⟩⟩
  obtain ⟨π,rt⟩ := route clear path
  have xtarget : InX v O p t l := by
    clear apart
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
  refine ⟨π,⟨fp,fm,rt.endslot,?_,?_⟩⟩
  · intro d _ notend
    rcases rt.loose d notend with eq|ed
    · rw [eq]
    have nd : π d ≠ d := fun e => by rw [e] at ed; exact lt_irrefl _ ed.2.2
    have np : π (π d) ≠ π d := fun e => nd (π.injective e)
    rw [same d ed.1 (fun e => apart (e.trans (rt.along d nd).2)),
      same (π d) ed.2.1 (fun e => apart (e.trans (rt.along (π d) np).2))]
    exact ed.2.2.le
  · rwa [same l xtarget apart]

private theorem pre_two_x_finish (td : Home v O t d) (claim : value v d (O d) < value v d {b,u})
    (hi : Walk (XArrow v O A p t) i n) (high : value v n (A n) ≤ value v n {h,f})
    (rx : InX v O p t r) (rL : A r = {L}) (lc : L ∉ C)
    (rPath : Walk (XArrow v O A p t) r l) (out : ¬ Walk (XArrow v O A p t) i l)
    (ask : value v l (A l) ≤ value v l J)
    (privateL : ∀ l, l ≠ p → v l L ≤ value v l (A l))
    (cut : value v p (O p) < v p L ∨ v m w < v m L)
    (fc : f ∈ C) (padC : pad ∈ C) (pc : J ⊆ C)
    (fill : ∀ z', (z' ∈ insert a (insert w ({h,z} : Finset G)) ∨ z' ∈ Alt O t g z) ↔
       (z' ∈ insert w (insert pad J) ∨ z' ∈ ({h,f} : Finset G)))
    (disH : ∀ z' ∈ ({h,f} : Finset G), z' ∉ insert w (insert pad J))
    (pd : pad ∉ J)
    (guard : Early.Guarded v O J) (mJ : Heads v m J (v m w)) : False := by
  obtain ⟨_,V,_,rack,both,more⟩ := R0.two_racks (R0.arms'.trans (pair_comm _ _)) td claim
  have same (l) (hx : InX v O p t l) := (both l hx).2
  have rise (l) (hl : Other p m l) := (more l hl).2
  let D := Alt O t g z
  let H : Finset G := {h,f}
  have io : Other p m i := ⟨R0.xi.1,fun e => R0.xi.2 (e.symm ▸ R0.inside)⟩
  have ro : Other p m r := ⟨rx.1,fun e => rx.2 (e.symm ▸ R0.inside)⟩
  have active : V i = D := (same i R0.xi).trans (R0.pose.left R0.slot)
  obtain ⟨π,deliver,stable⟩ := R0.pre_x_delivery same R0.xi hi high
  let V' := switched V π i H
  have rack' : Rack v (fun l => v l h) J p m (insert w (insert pad J)) V' := by
    apply rack.reticket io π deliver.fp deliver.fm H (insert w (insert pad J))
    · simpa only [active] using fill
    · exact disH
    · exact .inr (.inr ⟨h,f,rfl,fun l => le_rfl,fun l => R0.highest.best l f fc⟩)
    · intro l ol ne
      right
      apply (rack.shape l ol).resolve_left
      intro eq
      have gg : g ∈ D := mem_insert_self ..
      exact ne (rack.uniq _ _ ol io g (eq.symm ▸ gg) (active.symm ▸ gg))
    · exact fun l ol => Heads.raise (guard l) (((R0.pose.rise l).trans (rise l ol)).trans (deliver.gain l ol))
    · exact deliver.gain
  have same' (t' : I) (tx : InX v O p t t') (off : ¬ Walk (XArrow v O A p t) i t') :
      V' t' = A t' := (stable t' off).trans (same _ tx)
  have nr : ¬ Walk (XArrow v O A p t) i r := fun e => out (e.trans rPath)
  have bare : V' r = {L} := (same' r rx nr).trans rL
  obtain ⟨ψ,second⟩ := R0.pre_x_late_delivery same' rx rPath out ask
  have rack'' : Rack v (fun l => v l h) J p m {w,L,pad} (switched V' ψ r J) := by
    apply rack'.deliver ro second
    · intro z'
      rw [bare]
      simp only [mem_insert,mem_singleton]
      tauto
    · intro z' hj
      simp only [mem_insert,mem_singleton]
      have hjc := pc hj
      exact fun bad => bad.elim (fun e => R0.wc (e ▸ hjc))
        (fun bad => bad.elim (fun e => lc (e ▸ hjc)) (fun e => pd (e ▸ hj)))
    · exact .inl rfl
  have wl : w ≠ L := by
    intro eq
    have atP : A p = {L} := eq ▸ R0.bare
    have it : r ≠ t := fun e => rx.2 (e.symm ▸ (.refl : Home v O t t))
    have pt := (distinct R0.paid).1
    have unique := R0.pose.full R0.paid (R0.toTwoLow.alt_parts R0.zt)
    exact rx.1 (unique.2 r p L
      (by simp [Function.update_of_ne it,rL]) (by simp [Function.update_of_ne pt,atP]))
  exact R0.toDeposit.two_way rack'' padC lc wl
    (fun l ol => ((rise l ol).trans (deliver.gain l ol)).trans (second.gain l ol))
    privateL cut (guard p) mJ

theorem other_guard (l : I) (tl : Home v O t l) : value v l {b,u} ≤ value v l (O l) := by
  apply le_of_not_gt
  intro bid
  obtain ⟨s,L,D⟩ := R0.cut
  obtain ⟨n,_,path,ask⟩ := R0.exit
  have ha : h ≠ a := fun eq => (distinct R0.paid).2.1
    (R0.paid.unique p m a R0.ap (eq ▸ R0.toTwoLow.at_m))
  have high : value v n (A n) ≤ value v n {h,a} := by
    rw [pair_comm a z] at ask
    exact ask.le.trans (major_pair R0.trial.nn ha (R0.highest.best n z (R0.tc R0.zt)))
  have sub : Alt O t g x ⊆ C :=
    insert_subset R0.spare.mem ((erase_subset ..).trans (R0.paid.active t (by simp)).2)
  have guard := Heads.raise R0.second.m_bound R0.mh
  apply R0.pre_two_x_finish tl bid path high D.outside D.bare D.free D.path R0.separated'
    R0.live.le D.pay D.cut (R0.pc R0.ap) (R0.tc R0.xt) sub _ _ _ (R0.alt_heads R0.xt) guard
  · intro f
    rw [R0.alt_eq,R0.swap.alt_eq]
    simp only [mem_insert,mem_singleton]
    tauto
  · intro f hf
    have hw : h ≠ w := fun eq => R0.wc (eq ▸ R0.highest.label)
    have aw : a ≠ w := fun eq => R0.wc (eq ▸ R0.pc R0.ap)
    have ag : a ≠ g := fun eq => R0.spare.free p (eq ▸ R0.ap)
    rw [R0.swap.alt_eq]
    rcases mem_insert.mp hf with eq|eq
    · rw [eq];simp [hw,R0.hz_ne R0.xt,R0.toTwoLow.hg,R0.hz_ne R0.zt,R0.hz_ne R0.yt]
    rw [mem_singleton.mp eq]
    simp [aw,R0.distinct_pt R0.ap R0.xt,ag,R0.distinct_pt R0.ap R0.zt,R0.distinct_pt R0.ap R0.yt]
  · simp [Alt,R0.distinct_tg R0.xt]

theorem oriented : c = a ∧ e = b := by
  have cp := R0.cp
  have ep := R0.ep
  rw [R0.arms'] at cp ep
  have ca : c = a := (mem_insert.mp cp).resolve_right (fun cb =>
    (R0.other_guard k R0.home).not_gt ((mem_singleton.mp cb) ▸ R0.offer))
  exact ⟨ca,mem_singleton.mp ((mem_insert.mp ep).resolve_left
    (fun ea => R0.ce (ca.trans ea.symm)))⟩

#print axioms other_guard
#print axioms oriented
end Rivals
end EFXNPlusFive.CommonTopMenu
