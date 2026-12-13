import EFXNPlusFive.CommonLastParts

/-! Literal opposition bills and the current J owner's strict prices
for [999]. The guards needed here use M, the initial mixed pairs, and
the old T and T+g bounds, not a fresh whole-price assumption. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}
  {b z x y w : G} {d : I} {Q J : Finset G}

namespace Flip
variable (F : Flip v C rank O p t m h u g z a b)
include F

theorem low_u (M : Whole v A {h,u}) (xc : x ∈ C) : Whole v A {u,x} := by
  rw [pair_comm]
  exact fun i => (major_pair F.trial.nn F.toTwoLow.hu (F.highest.best i x xc)).trans (M i)

theorem low_g (rise : Rise v O A) (xt : x ∈ O t) : Whole v A {x,g} :=
  fun i => ((F.toTwoLow.first_cut F.mixed).2.2 i x xt).trans (rise i)

theorem last_J_guard (rise : Rise v O A) (M : Whole v A {h,u}) (wt : w ∈ O t) :
    Early.Guarded v A {u,w,g} :=
  fun i => three_bills F.trial.nn (F.tg wt) (F.low_u M (F.tc wt) i)
    (F.low_u M F.toTwoLow.spare.mem i) (F.low_g rise wt i)

theorem last_t_guard (rise : Rise v O A) (M : Whole v A {h,u}) (tt : O t = {r,s,w})
    (guard : Early.Guarded v A {a,s,r}) : Early.Guarded v A {a,u,r} := by
  obtain ⟨rt,st,_,rs,_⟩ := F.last_distinct tt
  intro i
  have ar := guard i s (by simp)
  rw [erase_insert_of_ne (F.pt_ne F.ap st),
    erase_insert (show s ∉ ({r} : Finset G) by simp [rs.symm])] at ar
  exact three_bills F.trial.nn (F.tu rt).symm ((F.mixed i a F.ap).trans (rise i))
    ar (F.low_u M (F.tc rt) i)

theorem last_d_guard (rise : Rise v O A) (st : s ∈ O t) (wt : w ∈ O t) :
    Early.Guarded v A {w,g,s} := by
  intro i
  have ws : ({w,s} : Finset G) ⊆ O t :=
    insert_subset wt (singleton_subset_iff.mpr st)
  exact three_bills F.trial.nn (F.tg st).symm (F.low_g rise wt i)
    (((mono_value F.trial.nn i ws).trans (F.tsource i)).trans (rise i))
    (by rw [pair_comm];exact F.low_g rise st i)

theorem last_quad_guard (rise : Rise v O A) (tripl : ∀ x ∈ O t, Whole v A (Ticket O t g x)) :
    Early.Guarded v A (insert g (O t)) := by
  intro i x hx
  by_cases e : g = x
  · rw [← e,erase_insert (F.toTwoLow.spare.free t)]
    exact (F.tsource i).trans (rise i)
  rw [erase_insert_of_ne e]
  exact tripl x ((mem_insert.mp hx).resolve_left (Ne.symm e)) i

theorem last_demand (D : Pose v O p t m {h,b} {u,w,g} A σ) (hd : σ d = m)
    (wt : w ∈ O t)
    (gain : max (value v d {h,u}) (value v d {u,w,b}) < value v d {u,w,g}) :
    v d h < v d w + v d g ∧
    max (value v d (O t)) (value v d {h,g}) < value v d {a,u} := by
  have off : ¬ Home v O t d := by
    intro ti
    exact F.outside ((show d = m from (D.frozen _ ti).symm.trans hd) ▸ ti)
  have sum := (le_max_left _ _).trans_lt gain
  have sum' := (le_max_right _ _).trans_lt gain
  rw [triple_price v d (F.tu wt).symm F.ug (F.tg wt),pair_price v d F.toTwoLow.hu] at sum
  rw [triple_price v d (F.tu wt).symm F.ug (F.tg wt),
    triple_price v d (F.tu wt).symm F.bu.symm (F.pt_ne F.bp wt).symm] at sum'
  have bg : v d b < v d g := by linarith only [sum']
  refine ⟨by linarith only [sum],?_⟩
  obtain ⟨x,hx,high⟩ := F.toTwoLow.outside_price F.mixed off
  have cap := F.highest.best d
  rw [F.pp,mem_insert,mem_insert,mem_singleton] at hx
  rw [F.pp] at high
  have more := (le_max_right ..).trans_lt high
  rw [pair_price v d F.toTwoLow.hg] at more
  rcases hx with e|e|e
  · rw [e,erase_insert (show u ∉ ({a,b} : Finset G) by simp [(F.au F.ap).symm,F.bu.symm]),
      pair_price v d F.ab] at more
    linarith only [more,bg,cap a (F.pc F.ap)]
  · rw [e,erase_insert_of_ne (F.au F.ap).symm,
      erase_insert (show a ∉ ({b} : Finset G) by simp [F.ab]),pair_price v d F.bu.symm] at more
    linarith only [more,bg,cap u F.uc]
  rw [e,erase_insert_of_ne F.bu.symm,erase_insert_of_ne F.ab,erase_singleton,
    insert_empty_eq,pair_comm u a] at high
  exact high

theorem last_swap_block (D : Pose v O p t m {h,b} {u,w,g} A σ) (hd : σ d = m)
    (tt : O t = {r,s,w}) (price : value v t {a,s,r} < value v t {u,w})
    (guard : Early.Guarded v A {a,s,r}) (M : Whole v A {h,u})
    (highD : v d h ≤ value v d {a,s,r}) (buy : Heads v d {u,w,g} (value v d {a,s,r})) :
    False := by
  obtain ⟨rt,st,wt,rs,rw',sw⟩ := F.last_distinct tt
  have old := F.oldM
  rw [tt,triple_price v t rs rw' sw,pair_price v t F.toTwoLow.hu] at old
  have high := F.high
  rw [pair_price v t (F.au F.ap)] at high
  have above : v t h ≤ value v t {a,s,r} := by
    rw [triple_price v t (F.pt_ne F.ap st) (F.pt_ne F.ap rt) rs.symm]
    linarith only [old,high,F.highest.best t w (F.tc wt)]
  have up : value v t {a,s,r} ≤ value v t {u,w,g} := price.le.trans
    (mono_value F.trial.nn t (by intro i hi;simp only [mem_insert,mem_singleton] at hi ⊢;tauto))
  exact F.last_exchange D hd (F.last_original tt) (F.last_J_guard D.rise M wt) guard
    (above.trans up) highD (heads_of_ge F.trial.nn up) buy

end Flip
#print axioms Flip.last_demand
#print axioms Flip.last_swap_block
end
end EFXNPlusFive.CommonTopMenu
