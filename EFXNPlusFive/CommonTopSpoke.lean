import EFXNPlusFive.CommonTopBypass

/-! An actual two-body state after the first anchor discharge.
Every price at left, right and the hole is checked on physical labels. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B N : I → Finset G} {Q J Y : Finset G} {q y w c d l : G} {s : I}


structure Spoke (v : I → G → ℝ) (C : Finset G) (O : I → Finset G)
    (p t m : I) (P Q J : Finset G)
    (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  state : Pose v O p t m P J A σ
  parts : Parts C P Q J
  pp : P.card = 2
  jj : 2 ≤ J.card
  jguard : Early.Guarded v A J
  phome : HomeGuard v O t P
  jhome : HomeGuard v O t J

namespace Spoke
variable (D : Spoke v C O p t m P Q J A σ)
include D

theorem pguard (L : TwoLow v C rank O p t m h u g) : Early.Guarded v A P :=
  fun i => Heads.raise (L.atom_pair D.parts.swap.core_middle D.pp i)
    ((L.paid.paid i h L.h_core).trans (D.state.rise i))

theorem ask (L : TwoLow v C rank O p t m h u g)
    (sub : Y ⊆ Q) (yy : Y.card = 2) : HomeGuard v O t Y := by
  have atom := L.atom_pair (sub.trans D.parts.core_middle) yy
  exact D.state.current_home L.trial.toSelected (D.parts.into D.pp.ge yy.ge D.jj sub)
    (fun i => ⟨D.pguard L i,Heads.raise (atom i)
      ((L.paid.paid i h L.h_core).trans (D.state.rise i)),D.jguard i⟩)

theorem over (E : Compass v C rank O p t m h u g z a b) (gj : g ∈ J)
    (sub : Y ⊆ Q) (yy : 2 ≤ Y.card) (guard : Early.Guarded v A Y) :
    value v t Y < value v t (O t) :=
  D.state.strict_home E.trial.toSelected (D.parts.into D.pp.ge yy D.jj sub)
    (fun i => ⟨D.pguard E.toTwoLow i,guard i,D.jguard i⟩)
    (E.no_empty D.state gj (D.state.right E.paid (σ.apply_symm_apply m)))

theorem finish (L : TwoLow v C rank O p t m h u g) (guard : Early.Guarded v A Q)
    (high : v t h ≤ value v t Q) (bill : Heads v t J (value v t Q)) : False :=
  L.trial.no (D.state.finish_menu L.trial.nn L.paid D.parts
    (Subset.refl _) (Subset.refl _) (fun i => ⟨D.pguard L i,guard i,D.jguard i⟩)
    ⟨Heads.raise (L.atom_pair D.parts.swap.core_middle D.pp t) high,
      covered L.trial.nn le_rfl,bill⟩)

theorem no_bare (L : TwoLow v C rank O p t m h u g)
    (loose : Y ⊆ Q) (yy : Y.card = 2) (high : v t h ≤ value v t Y)
    (bill : Heads v t J (value v t Y)) (sub : H ⊆ Q) (hh : H.card = 2)
    (src : OuterSource v O t A s) (np : σ s ≠ p) (nm : σ s ≠ m)
    (act : Slide v O t A B s H) : False :=
  L.no_pair_bare D.state D.parts D.pp.ge D.jj (D.pguard L) D.jguard loose yy high
    (Heads.raise (L.atom_pair D.parts.swap.core_middle D.pp t) high) bill sub hh src np nm act

end Spoke

omit [Fintype I] [Fintype G] in
theorem pair_into : ({a,c} : Finset G) ⊆ insert c {a,y} :=
  insert_subset (by simp) (singleton_subset_iff.mpr (by simp))

omit [Fintype I] [Fintype G] in
theorem insert_size (ay : a ≠ y) (c : G) : 2 ≤ (insert c ({a,y} : Finset G)).card :=
  (card_pair ay).ge.trans (card_le_card (subset_insert _ _))

namespace Compass
variable (E : Compass v C rank O p t m h u g z a b)
include E

theorem hq (hq : q ∈ insert b (O t)) (qz : q = b ∨ q = z) :
    value v t {h,z} ≤ value v t {h,q} := by
  rw [pair_price v t (E.pad_h hq),pair_price v t (E.toTwoLow.not_top E.zt)]
  exact add_le_add le_rfl (qz.elim (fun eq => eq ▸ E.b_big.le) (fun eq => eq ▸ le_rfl))

theorem heavy_side (R : Palette (O t) b x y c d) (yt : y ∈ O t) (yz : y ≠ z) :
    (x = b ∨ x = z) ∨ (c = b ∨ c = z) := by
  rcases R.cases (mem_insert_self b (O t)) with bx|by'|bc|bd
  · exact .inl (.inl bx.symm)
  · exact (E.pt_ne E.bp yt by').elim
  · exact .inr (.inl bc.symm)
  rcases R.cases (mem_insert_of_mem E.zt) with zx|zy|zc|zd
  · exact .inl (.inr zx.symm)
  · exact (yz zy.symm).elim
  · exact .inr (.inr zc.symm)
  exact (E.pt_ne E.bp E.zt (bd.trans zd.symm)).elim

theorem two_heavy (R : Palette (O t) b x y c d) (yt : y ∈ O t) (yz : y ≠ z)
    (ct : c ∈ O t) (cz : c ≠ z) : (x = b ∨ x = z) ∧ O t = {y,c,z} := by
  have mark := (E.heavy_side R yt yz).resolve_right
    (not_or.mpr ⟨(E.pt_ne E.bp ct).symm,cz⟩)
  have sub : ({y,c,z} : Finset G) ⊆ O t :=
    insert_subset yt (insert_subset ct (singleton_subset_iff.mpr E.zt))
  refine ⟨mark,eq_of_subset_of_card_le sub ?_ |>.symm⟩
  rw [E.triple,card_insert_of_notMem (show y ∉ ({c,z} : Finset G) by simp [R.yc,yz]),
    card_pair cz]

theorem switch_price (R : Palette (O t) b x y c d) (db : d = b)
    (ax : value v t (insert c {a,y}) < value v t (O t)) : v t a < v t x := by
  rw [R.unpad E.off_b db,triple_price v t R.xy R.xc R.yc,
    triple_price v t (E.pad_a R.cm).symm R.yc.symm (E.pad_a R.ym),
    add_left_comm,add_comm (v t c) (v t y)] at ax
  exact lt_of_add_lt_add_right ax

theorem high_switch (R : Palette (O t) b x y c d) (db : d = b)
    (hy : value v t (insert c {h,x}) < value v t (O t)) : False := by
  rw [R.unpad E.off_b db,triple_price v t R.xy R.xc R.yc,
    triple_price v t (E.pad_h R.cm).symm R.xc.symm (E.pad_h R.xm),
    add_left_comm,add_comm (v t c) (v t x),add_left_comm (v t x) (v t y)] at hy
  exact (E.highest.best t y (E.pad_core R.ym)).not_gt (lt_of_add_lt_add_right hy)

end Compass

#print axioms Spoke.ask
#print axioms Spoke.no_bare
#print axioms Compass.two_heavy
#print axioms Compass.high_switch

end
end EFXNPlusFive.CommonTopMenu
