import EFXNPlusFive.CommonTopAnchor

/-! Actual-price menus and the compulsory demand of a two-anchor
four-pool. The active slots may be interchanged only when both
labels lie outside the original omitted cone. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {Q J Y Z : Finset G} {q y : G} {s : I}

omit [Fintype I] [Fintype G] [DecidableEq I] in
theorem covered (nn : ∀ i g, 0 ≤ v i g) {i : I} {w : ℝ} (pay : value v i Q ≤ w) :
    Heads v i Q w :=
  fun _ _ => (mono_value nn i (erase_subset _ _)).trans pay

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
theorem Seen.new (rise : Rise v O A) (bad : ¬ Whole v A J) : Seen v O J := by
  unfold Whole at bad
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  exact ⟨i,(rise i).trans hi.le⟩

namespace Pose
variable (D : Pose v O p t m P H A σ)
include D

omit [Fintype I] in
theorem finish_menu (nn : ∀ i g, 0 ≤ v i g) (U : PaidThree v C {p,t,m} O)
    (S : Parts C Y Q Z) (left : P ⊆ Y) (right : H ⊆ Z)
    (prices : ∀ i, Buys v Y Q Z i (value v i (A i)))
    (tprice : Buys v Y Q Z t (value v t Q)) : ∃ f, IsEFX v f := by
  apply board_finish nn U S σ
  intro i
  by_cases it : i = t
  · subst i;simpa [board,D.frozen.hole,(distinct U).1.symm] using tprice
  have nt : σ i ≠ t := fun eq => it (σ.injective (eq.trans D.frozen.hole.symm))
  apply (prices i).mono
  apply mono_value nn
  rw [D.mounts,Function.comp_apply]
  unfold board
  split_ifs <;> first | exact left | exact right | exact Subset.rfl

omit [Fintype G] [Fintype I] [DecidableEq G] in
theorem turn (U : PaidThree v C {p,t,m} O) (op : ¬ Home v O t p) (om : ¬ Home v O t m) :
    Pose v O p t m H P A (σ.trans (Equiv.swap p m)) := by
  obtain ⟨pt,pm,tm⟩ := distinct U
  have pin : Fixed v O t (Equiv.swap p m) :=
    fun i hi => Equiv.swap_apply_of_ne_of_ne (fun e => op (e ▸ hi)) (fun e => om (e ▸ hi))
  refine ⟨?_,D.frozen.trans pin,D.home,D.more,D.clear⟩
  rw [D.mounts]
  funext i
  by_cases ip : σ i = p
  · simp [board,ip,pm.symm,tm.symm]
  by_cases im : σ i = m
  · simp [board,im,pm.symm,tm.symm]
  simp [board,Equiv.swap_apply_of_ne_of_ne ip im,ip,im]

end Pose

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem swap_pose (msrc : Source v O m) (D : Pose v O p t m P H A σ) :
    Pose v O p t m H P A (σ.trans (Equiv.swap p m)) :=
  D.turn L.paid (fun pt => (distinct L.paid).1 (L.psource.no_entry pt).symm)
    (fun tm => (distinct L.paid).2.2 (msrc.no_entry tm))

theorem four_demand (D : Pose v O p t m P H A σ) (S : Parts C P Q H)
    (pp : P.card = 2) (hh : H.card = 2) (seen : Seen v O Q)
    (high : v t h ≤ value v t H)
    (other : v t h ≤ value v t P ∨ v t h ≤ value v t Q) :
    ¬ Early.Guarded v A Q := by
  intro pay
  have pa := L.atom_pair S.swap.core_middle pp
  have ha := L.atom_pair S.core_right hh
  have cap (i) := L.paid.paid i h L.h_core
  have po : Early.Guarded v O P := fun i => Heads.raise (pa i) (cap i)
  have ho : Early.Guarded v O H := fun i => Heads.raise (ha i) (cap i)
  rcases other with hp|hq
  · have term := D.terminal L.trial.nn L.paid S po ho pay seen
    obtain ⟨X,bad⟩ := term.defect L.trial.no
    have old (i j) (jt : j ≠ t) : Heads v i (Function.update A t Q j) (value v i (O i)) := by
      rw [Function.update_of_ne jt];exact D.old_heads L.paid po ho j jt i
    have slots := (D.trident L.paid Q).swap
    have head (j) (jt : j ≠ t) : Heads v t (Function.update A t Q j) (v t h) := by
      rw [Function.update_of_ne jt]
      by_cases jp : σ j = p
      · rw [D.left jp];exact pa t
      by_cases jm : σ j = m
      · rw [D.right L.paid jm];exact ha t
      have nt : σ j ≠ t := fun e => jt (σ.injective (e.trans D.frozen.hole.symm))
      obtain ⟨x,_,eq⟩ := L.paid.bare (σ j) (by simp [jp,nt,jm])
      rw [D.aside jp jm,eq];exact bare_heads (L.trial.nn t h)
    have hit := (L.two_exits term bad old slots.core (by
      rw [slots.left];exact fun j jt => Heads.raise (head j jt) hp)).1
    apply bad.at_hole L.trial.nn hit
    rw [slots.middle]
    exact fun j hj => Heads.raise (head j (fun e => hj (e ▸ bad.pool))) high
  exact L.trial.no (D.direct L.trial.nn L.paid S po ho pay
    (Heads.raise (pa t) hq) (Heads.raise (ha t) hq))

/-- Either pad the released packet in the old allocation, or take
the padded packet at the hole in the new one. The former option
requires its actual heads already to be paid *before* the shift. -/
theorem pad_menu (D : Pose v O p t m P H A σ)
    (S : Parts C P (insert y J) H) (fresh : y ∉ J) (hh : H.card = 2)
    (left : σ s = p) (act : Slide v O t A B s J)
    (old : Early.Guarded v A (insert y P)) (ask : Early.Guarded v A J)
    (high : v t h ≤ max (value v t (insert y P)) (value v t J)) : False := by
  have ha := L.atom_pair S.core_right hh
  have atom (i) := Heads.raise (ha i) ((L.paid.paid i h L.h_core).trans (D.rise i))
  have full := S.back fresh
  rcases le_total (value v t J) (value v t (insert y P)) with le|le
  · obtain ⟨τ,new⟩ := D.shift_left left act
    rw [max_eq_left le] at high
    apply L.trial.no
    apply new.finish_menu L.trial.nn L.paid full (Subset.refl _) (Subset.refl _)
    · intro i
      exact Buys.mono (show Buys v J (insert y P) H i (value v i (A i)) from
        ⟨ask i,old i,atom i⟩) (act.better.rise i)
    exact ⟨covered L.trial.nn le,covered L.trial.nn le_rfl,Heads.raise (ha t) high⟩
  rw [max_eq_right le] at high
  exact L.trial.no (D.finish_menu L.trial.nn L.paid full.swap
    (subset_insert _ _) (Subset.refl _) (fun i => ⟨old i,ask i,atom i⟩)
    ⟨covered L.trial.nn le,covered L.trial.nn le_rfl,Heads.raise (ha t) high⟩)

theorem u_menu (msrc : Source v O m) (D : Pose v O p t m P H A σ)
    (S : Parts C P (insert u J) H) (fresh : u ∉ J) (pp : P.card = 2) (hh : H.card = 2)
    (src : OuterSource v O t A s) (left : σ s = p) (act : Slide v O t A B s J)
    (home : HomeGuard v O t P) (ask : Early.Guarded v A J)
    (high : v t h ≤ value v t P ∨ v t h ≤ value v t J) : False := by
  have all := home.source D.home src (D.left left)
  have old : Early.Guarded v A (insert u P) := by
    intro i
    exact pad_heads L.trial.nn pp (all i) (fun z hz =>
      (L.plus_u msrc i z (S.swap.core_middle hz)).trans (D.rise i))
  apply L.pad_menu D S fresh hh left act old ask
  rcases high with hp|hj
  · exact (hp.trans (mono_value L.trial.nn _ (subset_insert _ _))).trans (le_max_left _ _)
  exact hj.trans (le_max_right _ _)

end TwoLow

#print axioms TwoLow.four_demand
#print axioms TwoLow.pad_menu
#print axioms TwoLow.u_menu

end
end EFXNPlusFive.CommonTopMenu
