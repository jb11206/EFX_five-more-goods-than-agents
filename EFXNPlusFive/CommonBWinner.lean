import EFXNPlusFive.CommonBBoard
import EFXNPlusFive.CommonInnerGSweep
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
  {v : I → G → ℝ} {O A B V U W : I → Finset G} {C P Q F J K D : Finset G}
  {rank : I → ℕ} {p t m i j k r l : I} {σ τ ρ : Equiv.Perm I}
  {h u g a b c e x y z q w f d : G} {Y : Finset I}

namespace BArm
variable (s : BArm v C rank O p t m k h u g a b z)
include s

theorem free_sub (_yt : y ∈ O t) :
    insert g ((O t).erase y) ⊆ C :=
  insert_subset s.gc ((erase_subset _ _).trans s.tc)

theorem hfree : h ∉ insert g (O t) :=
  fun he => (mem_insert.mp he).elim s.hg s.ht

theorem guardP (po : Pose v O p t m P (O m) A σ) (zp : A p = {z}) :
    v p h ≤ v p z := by
  simpa only [zp,value,sum_singleton] using (s.paid.paid p h s.highest.label).trans (po.rise p)

theorem room (yt : y ∈ O t) : (insert g ((O t).erase y)).card = 3 := by
  rw [card_insert_of_notMem (fun h' => s.gt (mem_of_mem_erase h')),
    card_erase_of_mem yt,s.triple]

theorem piece (_xT : x ∈ O t) :
    insert g ((O t).erase x) ⊆ insert g (O t) := insert_subset_insert g (erase_subset _ _)

theorem hot (yt : y ∈ O t) (po : Pose v O p t m {a,y} (O m) A σ) (zp : A p = {z})
    (fx : f ∈ insert g ((O t).erase y)) :
    value v m {h,f} < v m z := by
  have ay : a ≠ y := fun e => s.at' (e.symm ▸ yt)
  obtain ⟨B,Y,board',_⟩ := s.mounting po zp (card_pair ay) (s.freestock yt)
  have two : ((insert g ((O t).erase y)).erase f).card = 2 := by
    rw [card_erase_of_mem fx,s.room yt]
  obtain ⟨d,hd⟩ := card_pos.mp
    (show 0 < ((insert g ((O t).erase y)).erase f).card by rw [two];decide)
  have dw := mem_of_mem_erase hd
  have dc := s.free_sub yt dw
  have fc := s.free_sub yt fx
  have df := (mem_erase.mp hd).1
  have hf : h ≠ f := fun e => s.hfree (e.symm ▸ s.piece yt fx)
  have hd' : h ≠ d := fun e => s.hfree (e.symm ▸ s.piece yt dw)
  have zd : z ≠ d := fun e => s.zc (e.symm ▸ dc)
  have zh : z ≠ h := fun e => s.zc (e.symm ▸ s.highest.label)
  have zf : z ≠ f := fun e => s.zc (e.symm ▸ fc)
  have sep : Disjoint ({z,d} : Finset G) {h,f} := by
    exact disjoint_insert_left.mpr ⟨by simp [zh,zf],
      disjoint_singleton_left.mpr (by simp [hd'.symm,df])⟩
  apply lt_of_not_ge
  intro pay
  obtain ⟨W,done⟩ := board'.mount ⟨card_pair zd,by simp [insert_subset,dc]⟩
    ⟨card_pair hf,by simp [insert_subset,fc,s.highest.label]⟩
    (by simp [insert_subset,dw]) (by simp [insert_subset,fx]) sep
    (fun x hx => by
      have hold : v p z ≤ value v p ({z,d} : Finset G) := atom_le s.trial.nn p (by simp)
      rcases mem_insert.mp hx with rfl|core
      · exact hold
      exact ((s.highest.best p _ core).trans (s.guardP po zp)).trans hold)
    (fun x hx => by
      rcases mem_insert.mp hx with rfl|core
      · exact pay
      exact (s.highest.best m _ core).trans (atom_le s.trial.nn m (by simp)))
  exact s.trial.no4 ⟨_,_,_,done⟩

theorem budget (yt : y ∈ O t) (po : Pose v O p t m {a,y} (O m) A σ) (zp : A p = {z}) :
    v m h ≤ v m z ∧ ∀ x ∈ O t, Heads v m (insert g ((O t).erase x)) (v m z) := by
  have payment {f : G} (hf : f ∈ insert g ((O t).erase y)) := s.hot yt po zp hf
  have hg := payment (f := g) (mem_insert_self _ _)
  refine ⟨(atom_le s.trial.nn m (show h ∈ ({h,g} : Finset G) by simp)).trans hg.le,?_⟩
  intro x xt
  apply pad_heads s.trial.nn (by rw [card_erase_of_mem xt,s.triple])
  · obtain ⟨r,l,rl,eq⟩ := card_eq_two.mp (show ((O t).erase x).card = 2 by
      rw [card_erase_of_mem xt,s.triple])
    have rt := mem_of_mem_erase (show r ∈ (O t).erase x by rw [eq];simp)
    have lt := mem_of_mem_erase (show l ∈ (O t).erase x by rw [eq];simp)
    have can (d : G) (dt : d ∈ O t) (dy : d ≠ y) (e : G) (et : e ∈ O t) :
        value v m {e,d} ≤ v m z := by
      have hd : h ≠ d := fun eq => s.ht (eq.symm ▸ dt)
      exact (major_pair s.trial.nn hd (s.highest.best m e (s.tc et))).trans
        (payment (mem_insert_of_mem (mem_erase.mpr ⟨dy,dt⟩))).le
    rw [eq]
    by_cases ly : l = y
    · rw [pair_comm]
      exact can r rt (fun e => rl (e.trans ly.symm)) l lt
    exact can l lt ly r rt
  intro d hd
  exact (major_pair s.trial.nn s.hg (s.highest.best m d (s.tc (mem_of_mem_erase hd)))).trans hg.le

theorem current (rise : Rise v O A) (pay : ∀ i ∈ O t, Whole v A {i,g}) (xt : x ∈ O t) :
    Early.Guarded v A (insert g ((O t).erase x)) := by
  intro i
  exact pad_heads s.trial.nn (by rw [card_erase_of_mem xt,s.triple])
    ((s.paid.efx i t x xt).trans (rise i)) (fun _ hm => pay _ (mem_of_mem_erase hm) _)

end BArm

/-- An actual utility maximum at the same private label. The old
G heads are paid throughout; no assertion about alternate triples
as whole packets is built into the selection. -/
structure BWinner (v : I → G → ℝ) (C : Finset G) (rank : I → ℕ)
    (O : I → Finset G) (p t m k : I) (h u g a b z y : G)
    (A : I → Finset G) (σ : Equiv.Perm I) : Prop
    extends BArm v C rank O p t m k h u g a b z where
  yt : y ∈ O t
  pose : Pose v O p t m {a,y} (O m) A σ
  zp : A p = {z}
  keep : ∀ i ∈ O t, Whole v A {i,g}
  best : ∀ x ∈ O t, ∀ B τ, Pose v O p t m {a,x} (O m) B τ → B p = {z} →
    Rise v A B → (∃ i, value v i (A i) < value v i (B i)) → False

theorem BArm.winner (s : BArm v C rank O p t m k h u g a b z)
    (yt : y ∈ O t) (pose : Pose v O p t m {a,y} (O m) A σ) (zp : A p = {z})
    (gpay : ∀ i ∈ O t, Whole v A {i,g}) :
    ∃ x W ρ, BWinner v C rank O p t m k h u g a b z x W ρ := by
  let ok (D : Finset G) (B : I → Finset G) := B p = {z} ∧ Rise v A B ∧
    ∃ x ∈ O t, D = {a,x}
  obtain ⟨D,W,ρ,po,⟨here,rise,x,hx,rfl⟩,optimal⟩ :=
    choose_inner ok ⟨_,A,σ,pose,zp,fun _ => le_rfl,y,yt,rfl⟩
  exact ⟨x,W,ρ,s,hx,po,here,fun i hi j => (gpay i hi j).trans (rise j),
    fun d hd B τ po' same weak strict =>
      optimal _ B τ po' ⟨same,rise.trans weak,d,hd,rfl⟩ ⟨weak,strict⟩⟩

namespace BWinner
variable (s : BWinner v C rank O p t m k h u g a b z y A σ)
include s
theorem ay : a ≠ y := fun h => s.at' (h.symm ▸ s.yt)
theorem current_guard (xt : x ∈ O t) : Early.Guarded v A (insert g ((O t).erase x)) :=
  s.current s.pose.rise s.keep xt
theorem mh : v m h ≤ v m z := (s.budget s.yt s.pose s.zp).1
theorem ph : v p h ≤ v p z := s.guardP s.pose s.zp
theorem guardM (xt : x ∈ O t) : Heads v m (insert g ((O t).erase x)) (v m z) :=
  (s.budget s.yt s.pose s.zp).2 x xt
theorem guardAtP (xt : x ∈ O t) : Heads v p (insert g ((O t).erase x)) (v p h) :=
  heads_of_ge s.trial.nn ((mono_value s.trial.nn p (s.piece xt)).trans s.low.le)
theorem board :
    ∃ B Y, BBoard v C (insert h (insert g ((O t).erase y))) A B p m Y z ∧
      ∀ i, ¬ Home v O t i → B i = A i :=
  s.mounting s.pose s.zp (card_pair s.ay) (s.freestock s.yt)

end BWinner
#print axioms BArm.winner
#print axioms BWinner.guardM
end EFXNPlusFive.CommonTopMenu
