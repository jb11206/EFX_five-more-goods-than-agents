import EFXNPlusFive.CommonBTerminal
import EFXNPlusFive.CommonSponsorCap
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d : G} {Y : Finset I}


namespace BWinner
variable (s : BWinner v C rank O p t m k h u g a b z y A σ)
include s

theorem close : False := by
  classical
  obtain ⟨B,Y,bank,same⟩ := s.board
  let D := insert g (O t)
  let H := fun i => v i h
  have nn := s.trial.nn
  have ph : Pays v H D p (v p h) := ⟨le_rfl,heads_of_ge nn s.low.le⟩
  have core : D ⊆ C := insert_subset s.gc s.tc
  apply s.trial.no
  by_cases priced : Heads v m D (v m z)
  · obtain ⟨j,τ,hj,ready,last,fp,fm,change⟩ := s.change
    let w := σ.symm p
    have here : B w = {a,y} := (same w s.seat.1).trans (s.pose.left (σ.apply_symm_apply p))
    have swap (e : G) :
        (e ∈ insert z (insert h (insert g ((O t).erase y))) ∨ e ∈ B w) ↔
          (e ∈ ({z,h,a} : Finset G) ∨ e ∈ D) := by
      rw [here]
      simp only [D,mem_insert,mem_singleton,mem_erase]
      by_cases eq : e = y
      · subst e; simp [s.yt]
      tauto
    have dis (e : G) (he : e ∈ D) : e ∉ ({z,h,a} : Finset G) := by
      have ad : a ∉ D := fun hit => (mem_insert.mp hit).elim s.ga.symm s.at'
      simp [show e ≠ z from fun e' => s.zc (e' ▸ core he),
        show e ≠ h from fun e' => s.hfree (e' ▸ he),show e ≠ a from fun e' => ad (e' ▸ he)]
    have R := bank.rack s.highest s.guardD
    have fund (i : I) (io : Other p m i) : Pays v H D i (value v i (switched B τ w D i)) := by
      by_cases eq : i = j
      · subst i
        have buy : Pays v H D j (value v j D) := ⟨ready,heads_of_ge nn le_rfl⟩
        simpa [switched,w,last] using buy
      have skip : τ i ≠ w := fun e => eq (τ.injective (e.trans last.symm))
      by_cases fixed : τ i = i
      · have actual : switched B τ w D i = B i := by
          simp [switched,fixed,show i ≠ w from fun e => skip (fixed.trans e)]
        rw [actual]
        exact R.paid i io
      obtain ⟨sider,slot,below⟩ := change i eq fixed
      have aim : switched B τ w D i = O i := by
        simp only [switched,ite_eq_right skip,same _ sider.1,
          s.pose.aside (show σ (τ i) ≠ p from by rw [slot]; exact io.1)
            (show σ (τ i) ≠ m from by rw [slot];exact io.2),slot]
      rw [aim]
      have high := s.paid.paid i h s.highest.label
      exact ⟨high,heads_of_ge nn ((lt_of_not_ge below).le.trans high)⟩
    have R' := paid_switch R (r:=w) s.seat.2 fp fm swap dis fund
    have pp := ph.mono (atom_le nn p (show h ∈ ({h,a} : Finset G) by simp))
    have mp : Pays v H D m (value v m {z}) := by
      rw [value,sum_singleton];exact ⟨s.mh,priced⟩
    refine R'.finish nn {h,a} {z} (fun e => by simp only [mem_insert,mem_singleton];tauto)
      (fun e he hz => ?_) pp mp (bare_heads (sum_nonneg (fun _ _ => nn _ _)))
      (pair_heads nn mp.1 ((s.highest.best _ _ s.ac).trans mp.1)) ?_
    · apply s.zc
      rw [← mem_singleton.mp hz]
      exact (show ({h,a} : Finset G) ⊆ C from by simp [insert_subset,s.highest.label,s.ac]) he
    intro i io
    have budget := (R'.paid _ io).1
    exact ⟨pair_heads nn budget ((s.highest.best _ _ s.ac).trans budget),
      bare_heads (sum_nonneg (fun _ _ => nn _ _))⟩
  obtain ⟨W,R,_,_⟩ := s.upgrade bank same s.guardD
  have big : v m z ≤ value v m D := le_of_not_gt (fun cheap => priced (heads_of_ge nn cheap.le))
  have pp : Pays v H D p (value v p {z}) := by rw [value,sum_singleton];exact ph.mono s.ph
  have mp : Pays v H D m (value v m D) := ⟨s.mh.trans big,heads_of_ge nn le_rfl⟩
  exact R.finish nn {z} D (fun e => by simp only [D,mem_insert,mem_singleton])
    (fun e he hit => s.zc ((mem_singleton.mp he) ▸ core hit)) pp mp pp.2
    (bare_heads (sum_nonneg (fun _ _ => nn _ _)))
    (fun i io => ⟨bare_heads (sum_nonneg (fun _ _ => nn _ _)),(R.paid i io).2⟩)
end BWinner

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem no_b_arm
    (hm : Home v O t m) (ab : O p = {a,b}) (ne : a ≠ b)
    (low : value v p (insert g (O t)) < v p h)
    (bank : ∀ y ∈ O t, Whole v O {b,y})
    (rpaid : ∀ i, Home v O t i → ∀ y ∈ O t, value v i (insert g ((O t).erase y)) ≤ value v i (O i))
    (xt : x ∈ O t) (gbid : value v i (O i) < value v i {x,g})
    (yt : y ∈ O t) (pose : Pose v O p t m {a,y} (O m) A σ)
    (zp : A p = {z}) (zc : z ∉ C) (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (gpay : ∀ j ∈ O t, Whole v A {j,g})
    (tk : Home v O t k) (bid : value v k (O k) < value v k {b,u}) : False := by
  have start : BArm v C rank O p t m k h u g a b z :=
    ⟨s,hm,ab,ne,tk,bid,zc,priv,low,bank,rpaid,⟨i,x,xt,gbid⟩⟩
  obtain ⟨_,_,_,win⟩ := start.winner yt pose zp gpay
  exact win.close

theorem no_b_arm_of_g
    (hm : Home v O t m) (ab : O p = {a,b}) (ne : a ≠ b)
    (low : value v p (insert g (O t)) < v p h)
    (bank : ∀ y ∈ O t, Whole v O {b,y})
    (xt : x ∈ O t) (gbid : value v i (O i) < value v i {x,g})
    (pose : Pose v O p t m {x,g} (O m) A σ)
    (zp : A p = {z}) (zc : z ∉ C) (priv : ∀ j, j ≠ p → v j z ≤ value v j (O j))
    (tk : Home v O t k) : value v k {b,u} ≤ value v k (O k) := by
  apply le_of_not_gt
  intro bid
  have bad : ¬ HomeMixed v O p t u := fun mixed => bid.not_ge (mixed k tk b (by rw [ab];simp))
  have ba : O p = {b,a} := ab.trans (pair_comm a b)
  have sponsor := s.sponsored_cap hm
  have paid := s.r_alternates_paid hm bad ab bank ba ne.symm tk bid low.le sponsor
  obtain ⟨cap,bankM⟩ := sponsor x xt ⟨i,gbid⟩ z A σ pose zp zc priv
  obtain ⟨y,yt,exits⟩ := s.full_g_exits hm bad ab bank ba ne.symm tk bid xt pose zp zc priv
    low.le cap bankM
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < ((O t).erase y).card by
    rw [card_erase_of_mem yt,s.triple];decide)
  obtain ⟨W,τ,alt,bare,pay⟩ := exits e he
  exact s.no_b_arm hm ab ne low bank paid xt gbid (mem_of_mem_erase he) alt bare zc priv pay tk bid

end TwoLow
#print axioms TwoLow.no_b_arm_of_g
end EFXNPlusFive.CommonTopMenu
