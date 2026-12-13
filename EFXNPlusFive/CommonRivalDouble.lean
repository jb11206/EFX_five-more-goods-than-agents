import EFXNPlusFive.CommonRivalDelivery

/-! [1213],[1237]: put t on its actual award before transferring
the crossed ticket. A concurrent Y ticket can travel with the suffix,
but the disjoint X suffix outside the original cone really is fixed. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet CommonReach
noncomputable section
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A B W V : I → Finset G} {C P T M J K U D N : Finset G} {rank : I → ℕ}
  {h u g a b c e z x y w q : G} {p t m i j r s k d l : I} {σ τ ρ : Equiv.Perm I}

variable {n : I} {L : G}
namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem CrossReady.f_end (ready : R0.CrossReady V ρ d r l L)
    (rack : ThreeRack v h {b,x,g} p t m U W)
    (same : ∀ n, InX v O p t n → W n=V n)
    (keep : ∀ n, OffThree p t m n → value v n (O n) ≤ value v n (W n))
    (clear : Clear (OnSide (OffThree p t m) (Arc v W)))
    (path : Walk (OnSide (OffThree p t m) (Arc v W)) d n)
    (bid : value v n (W n) ≤ value v n {h,y})
    (part : Parts U T {w} {h,z,y})
    (reg : Regular v (fun i => v i h) {b,x,g} T) (ta : value v t (O t) ≤ value v t T) :
    False := by
  let post := swapIn W t T
  let H := ({h,y} : Finset G)
  let J := ({b,z,g} : Finset G)
  let F := ({w,h,z,y} : Finset G)
  have sub : J ⊆ insert b (insert g (O t)) := by simp [J,insert_subset,R0.zt]
  have pc : J ⊆ C := fun a ha => R0.armset_core a (sub ha)
  have guard : Early.Guarded v O J := R0.swap.j_old
  have rack0 : Rack v (fun i => v i h) {b,x,g} p m F post := by
    apply rack.place_t T _ _ _ reg ((R0.j_pay_at t).mono ta)
    · intro k;rw [part.cover];simp only [F,mem_insert,mem_singleton];tauto
    intro k kt bad
    rcases mem_insert.mp bad with kw|ot
    · exact part.pt k kt (mem_singleton.mpr kw)
    exact part.ph _ kt ot
  have rise (l) (ol : Other p m l) : value v l (A l) ≤ value v l (post l) := by
    by_cases lt : l=t
    · rw [lt,R0.pose.home _ .refl,show post t = T from swapIn_self ..]
      exact ta
    rw [show post l = W l from swapIn_off _ lt]
    by_cases tl : Home v O t l
    · rw [R0.pose.home _ tl];exact keep l ⟨ol,lt⟩
    rw [same _ ⟨ol.1,tl⟩];exact ready.turn.rise l
  have xd := Switch.d_in R0 ready.turn
  have od := R0.x_off_three xd
  have rx := ready.split.outside
  have ro := (R0.x_off_three rx).1
  have active : post d = {b,x,g} :=
    (swapIn_off _ od.2).trans ((same d xd).trans (ready.turn.pose.left ready.turn.slot))
  obtain ⟨π,deliver,stable⟩ := Switch.z_delivery R0 ready.turn same keep clear path bid T
  let V' := switched post π d H
  have rack' : Rack v (fun i => v i h) J p m (insert w (insert x J)) V' := by
    apply rack0.reticket od.1 π deliver.fp deliver.fm H (insert w (insert x J))
    · intro c;rw [active];simp only [F,J,H,mem_insert,mem_singleton];tauto
    · have hw : h ≠ w := fun eq => R0.wc (eq ▸ R0.highest.label)
      have yw : y ≠ w := fun eq => R0.wc (eq ▸ R0.tc R0.yt)
      intro c hc
      rcases mem_insert.mp hc with eq|eq
      · rw [eq];simp [J,hw,R0.hz_ne R0.xt,R0.he,R0.hz_ne R0.zt,R0.toTwoLow.hg]
      rw [mem_singleton.mp eq]
      simp [J,yw,R0.xy.symm,(R0.distinct_pt R0.bp R0.yt).symm,R0.zy.symm,R0.distinct_tg R0.yt]
    · exact .inr (.inr ⟨h,y,rfl,fun _ => le_rfl,fun n => R0.highest.best n y (R0.tc R0.yt)⟩)
    · intro a oa ne
      right
      apply (rack0.shape a oa).resolve_left
      intro eq
      exact ne (rack0.uniq _ _ oa od.1 b (by rw [eq];simp) (by rw [active];simp))
    · exact fun l ol => Heads.raise (guard l) (((R0.pose.rise l).trans (rise l ol)).trans (deliver.gain l ol))
    exact deliver.gain
  have nr : ¬ Walk (XArrow v O A p t) i r := fun e => ready.disjoint (e.trans ready.old_path)
  have bare : V' r = {L} := (stable r rx nr).trans ready.split.bare
  have ask : value v l (A l) ≤ value v l J := (ready.turn.rise l).trans ready.strict.le
  obtain ⟨ψ,second⟩ := R0.x_late_delivery stable rx ready.old_path ready.disjoint ask
  have rack'' : Rack v (fun l => v l h) J p m {w,L,x} (switched V' ψ r J) := by
    apply rack'.deliver ro second
    · intro f
      rw [bare]
      simp only [mem_insert,mem_singleton]
      tauto
    · intro f hj
      have pd : x ∉ J := by simp [J,(R0.distinct_pt R0.bp R0.xt).symm,R0.zx.symm,R0.distinct_tg R0.xt]
      simp only [mem_insert,mem_singleton]
      have hjc := pc hj
      exact fun bad => bad.elim (fun e => R0.wc (e ▸ hjc))
        (fun bad => bad.elim (fun e => ready.split.free (e ▸ hjc)) (fun e => pd (e ▸ hj)))
    exact .inl rfl
  have wl : w ≠ L := by
    intro eq
    have atP : A p = {L} := eq ▸ R0.bare
    have it := (R0.x_off_three rx).2
    have pt := (distinct R0.paid).1
    have unique := R0.pose.full R0.paid (R0.toTwoLow.alt_parts R0.zt)
    exact rx.1 (unique.2 r p L
      (by simp [Function.update_of_ne it,ready.split.bare]) (by simp [Function.update_of_ne pt,atP]))
  exact R0.toDeposit.two_way rack'' (R0.tc R0.xt) ready.split.free wl
    (fun l ol => ((rise l ol).trans (deliver.gain l ol)).trans (second.gain l ol))
    ready.split.pay ready.split.cut (guard p) (R0.m_triplet sub R0.swap.j_size)

end Rivals
#print axioms Rivals.CrossReady.f_end
end
end EFXNPlusFive.CommonTopMenu

