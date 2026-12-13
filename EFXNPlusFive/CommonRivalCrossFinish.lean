import EFXNPlusFive.CommonRivalSecond

/-! A crossed delivery: the first ticket is the triple, then a disjoint bare path receives the pair. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
variable {v : I → G → ℝ} {O A B V : I → Finset G} {C J : Finset G} {rank : I → ℕ}
  {h u g a b z x y w q L pad f : G} {p t m i j k l n r : I} {σ τ : Equiv.Perm I}

namespace Rivals
variable (R0 : Rivals v C rank O p t m h u g a b k a b z x y w q A B σ τ i j)
include R0

theorem two_x_cross
    (hi : Walk (XArrow v O A p t) i n) (high : value v n (A n) ≤ value v n J)
    (rx : InX v O p t r) (rL : A r = {L}) (lc : L ∉ C)
    (rPath : Walk (XArrow v O A p t) r l) (out : ¬ Walk (XArrow v O A p t) i l)
    (ask : value v l (A l) ≤ value v l {h,f})
    (privateL : ∀ l, l ≠ p → v l L ≤ value v l (A l))
    (cut : value v p (O p) < v p L ∨ v m w < v m L)
    (fc : f ∈ C) (padC : pad ∈ C) (pc : J ⊆ C)
    (fill : ∀ z', (z' ∈ insert b (insert w ({h,z} : Finset G)) ∨ z' ∈ Alt O t g z) ↔
       (z' ∈ insert w (insert pad ({h,f} : Finset G)) ∨ z' ∈ J))
    (disJ : ∀ z' ∈ J, z' ∉ insert w (insert pad ({h,f} : Finset G)))
    (ph : pad ∉ ({h,f} : Finset G))
    (guard : Early.Guarded v O J) (mJ : Heads v m J (v m w)) : False := by
  obtain ⟨V,rack,same,rise⟩ := R0.mixed_rack
  let D := Alt O t g z
  let H : Finset G := {h,f}
  have io : Other p m i := ⟨R0.xi.1,fun e => R0.xi.2 (e.symm ▸ R0.inside)⟩
  have ro : Other p m r := ⟨rx.1,fun e => rx.2 (e.symm ▸ R0.inside)⟩
  have active : V i = D := (same i R0.xi).trans (R0.pose.left R0.slot)
  obtain ⟨π,deliver,stable⟩ := R0.x_delivery same R0.xi hi high
  let V' := switched V π i J
  have rack' : Rack v (fun l => v l h) J p m (insert w (insert pad H)) V' := by
    apply rack.reticket io π deliver.fp deliver.fm J (insert w (insert pad H))
    · simpa only [active] using fill
    · exact disJ
    · exact .inl rfl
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
  obtain ⟨ψ,second⟩ := R0.x_late_delivery same' rx rPath out ask
  have rack'' : Rack v (fun l => v l h) J p m {w,L,pad} (switched V' ψ r H) := by
    apply rack'.deliver ro second
    · intro z'
      rw [bare]
      simp only [H,mem_insert,mem_singleton]
      tauto
    · intro z' hr
      have hc : z' ∈ C := by
        rcases mem_insert.mp hr with rfl|e
        · exact R0.highest.label
        rwa [mem_singleton.mp e]
      simp only [mem_insert,mem_singleton]
      exact fun bad => bad.elim (fun e => R0.wc (e ▸ hc))
        (fun bad => bad.elim (fun e => lc (e ▸ hc)) (fun e => ph (e ▸ hr)))
    · exact .inr (.inr ⟨h,f,rfl,fun l => le_rfl,fun l => R0.highest.best l f fc⟩)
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

end Rivals
#print axioms Rivals.two_x_cross
end EFXNPlusFive.CommonTopMenu
