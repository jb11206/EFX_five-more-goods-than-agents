import EFXNPlusFive.CommonTopSoleSwing

/-! [1379] Every outside alternate claim is at p. The preferred mixed ticket there pays every deletion of T+g. -/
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
variable {d₀ d₁ : I} {X : Finset I}

open EFXNPlusFive.CommonReach
variable {R U V W : Finset G}

def Quota (v : I → G → ℝ) (O : I → Finset G) (t : I) (g h : G) (i : I) (w : ℝ) : Prop :=
  v i h ≤ w ∧ Heads v i (insert g (O t)) w

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem Quota.up {w w' : ℝ} (pay : Quota v O t g h i w) (high : w ≤ w') :
    Quota v O t g h i w' := ⟨pay.1.trans high, Heads.raise pay.2 high⟩

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem quota_iff {w : ℝ} (free : g ∉ O t) :
    Quota v O t g h i w ↔
      v i h ≤ w ∧ value v i (O t) ≤ w ∧ ∀ x ∈ O t, value v i (Alt O t g x) ≤ w := by
  constructor
  · intro paid
    refine ⟨paid.1,?_,?_⟩
    · simpa only [erase_insert free] using paid.2 g (mem_insert_self ..)
    intro x hx
    simpa only [erase_insert_of_ne (show g ≠ x from fun e => free (e ▸ hx))]
      using paid.2 x (mem_insert_of_mem hx)
  rintro ⟨high,base,alts⟩
  refine ⟨high,?_⟩
  intro x hx
  rcases mem_insert.mp hx with xg|xt
  · rwa [xg,erase_insert free]
  rw [erase_insert_of_ne (show g ≠ x from fun e => free (e ▸ xt))]
  exact alts x xt

namespace Sole
variable (F : Sole v C rank O p t m h u g a b)
include F

theorem only_alt (zt : z ∈ O t) (ip : i ≠ p) : value v i (Alt O t g z) ≤ value v i (O i) := by
  by_contra! bid
  obtain ⟨x,hx,high,dear⟩ := F.top_m
  have first := (atom_le F.trial.nn m (show h ∈ ({h,g} : Finset G) by simp)).trans
    ((le_max_right _ _).trans high.le)
  exact F.support zt bid ip x hx first dear

theorem quota_other (ip : i ≠ p) : Quota v O t g h i (value v i (O i)) :=
  (quota_iff (F.spare.free t)).mpr ⟨F.setup.cap i,F.tsource i,fun _ xt => F.only_alt xt ip⟩

theorem p_alt (zt : z ∈ O t) : value v p (Alt O t g z) ≤ value v p {a,u} := by
  by_contra! high
  have bid := F.buy.trans high
  obtain ⟨x,hx,top,_⟩ := F.top_m
  have first := (atom_le F.trial.nn m (show h ∈ ({h,g} : Finset G) by simp)).trans
    ((le_max_right _ _).trans top.le)
  have highM := first.trans (mono_value F.trial.nn _ (erase_subset ..))
  have S := crossed F.E_parts zt F.hg
  have tm := F.t_gain zt bid
  obtain ⟨pt,pm,mt⟩ := distinct F.paid
  apply F.trial.no
  apply board_finish F.trial.nn F.paid S (Equiv.refl _)
  intro j
  change Buys v (Alt O t g z) {h,z} (insert u (O p)) j
    (value v j (board O p t m (Alt O t g z) {h,z} (insert u (O p)) j))
  by_cases jp : j = p
  · rw [jp];simp only [board,↓reduceIte]
    have cost := F.away_head zt bid.le
    exact ⟨cost.2,cost.1,Heads.raise F.top_p high.le⟩
  by_cases jt : j = t
  · rw [jt];simp only [board,ite_eq_right pt.symm,↓reduceIte]
    have cost := F.away_head zt tm.le
    exact ⟨cost.2,cost.1,Heads.raise (F.oldE pt.symm) tm.le⟩
  by_cases jm : j = m
  · rw [jm];simp only [board,ite_eq_right pm.symm,ite_eq_right mt.symm,↓reduceIte]
    have cost := F.m_head zt bid highM
    exact ⟨cost.2,cost.1,covered F.trial.nn le_rfl⟩
  simp only [board,ite_eq_right jp,ite_eq_right jt,ite_eq_right jm]
  exact ⟨F.alt_heads zt j,F.pair_guarded F.h_core (F.tc zt) j,F.oldE jp⟩

theorem quota_A : Quota v O t g h p (value v p {a,u}) :=
  (quota_iff (F.spare.free t)).mpr
    ⟨(F.setup.cap p).trans F.buy.le,(F.tsource p).trans F.buy.le,fun _ hx => F.p_alt hx⟩

theorem quota_H (xe : x ∈ insert u (O p)) : Quota v O t g h p (value v p {h,x}) := by
  rcases mem_insert.mp xe with eq|xp
  · rw [eq]
    exact F.quota_A.up (major_pair F.trial.nn F.hu (F.highest.best p a (F.pc F.ap)))
  have high := atom_le F.trial.nn p (show h ∈ ({h,x} : Finset G) by simp)
  have tbound : value v p (O t) ≤ value v p {h,x} := by
    have px : value v p (O p) ≤ value v p {h,x} := by
      obtain ⟨y,xy,pp⟩ := split_pair F.pair xp
      have yp : y ∈ O p := by rw [pp];simp
      have hx : h ≠ x := fun eq =>
        (distinct F.paid).2.1 (F.paid.unique _ _ _ xp (eq ▸ F.at_m))
      rw [pp,pair_comm x y]
      exact major_pair F.trial.nn hx (F.highest.best p y (F.pc yp))
    exact (F.tsource p).trans px
  exact (quota_iff (F.spare.free t)).mpr ⟨high,tbound,fun _ hz =>
    F.p_order F.paid_g F.ap F.outside F.buy hz xp⟩

end Sole

#print axioms Sole.only_alt
#print axioms Sole.quota_A
#print axioms Sole.quota_H

end
end EFXNPlusFive.CommonTopMenu
