import EFXNPlusFive.CommonTopDrift

/-! An omission ledger with implied original-cone payments and
honest transfer of active slots. After realising a terminal, the
T comparison price is not used for the new holder's own tests. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset
open EFXNPlusFive.CommonTopRepair
open EFXNPlusFive.Quartet
open EFXNPlusFive.CommonJoint
noncomputable section

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O : I → Finset G} {C P T H : Finset G} {rank : I → ℕ}
variable {p t m i k r e j : I} {h g u x z a b : G} {σ τ ρ : Equiv.Perm I}


variable {A B : I → Finset G} {s : I} {Q : Finset G}

/-- p and m index the two active slots in the old deck, not their
present holders.  σ maps current rows back to these indices. The
entry O t is a comparison receipt only; its labels are never used
in an installed deck unless explicitly put there. -/
structure Pose (v : I → G → ℝ) (O : I → Finset G) (p t m : I)
    (P H : Finset G) (A : I → Finset G) (σ : Equiv.Perm I) : Prop where
  mounts : A = board O p t m P (O t) H ∘ σ
  frozen : Fixed v O t σ
  home : Still v O t A
  more : Advance v O A
  clear : Settled v O t A

namespace Pose
variable (D : Pose v O p t m P H A σ)
include D

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem rise : Rise v O A := D.more.rise

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem left (eq : σ i = p) : A i = P := by
  simp [D.mounts,eq,board]

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem right (U : PaidThree v C {p,t,m} O) (eq : σ i = m) : A i = H := by
  obtain ⟨_,pm,tm⟩ := distinct U
  simp [D.mounts,eq,board,pm.symm,tm.symm]

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem aside (np : σ i ≠ p) (nm : σ i ≠ m) : A i = O (σ i) := by
  rw [D.mounts,Function.comp_apply]
  by_cases nt : σ i = t
  · simp [board,nt,show t ≠ p from fun e => np (nt.trans e)]
  simp [board,np,nm,nt]

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem aside_whole (src : OuterSource v O t A s) (np : σ s ≠ p)
    (nm : σ s ≠ m) : Whole v A (A s) :=
  src.old_bare D.home (D.frozen.out src.1) (D.aside np nm)

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem aside_mem (U : PaidThree v C {p,t,m} O) (out : ¬ Home v O t s)
    (np : σ s ≠ p) (nm : σ s ≠ m) : ∃ q, q ∉ C ∧ A s = {q} := by
  have nt : σ s ≠ t := fun e => D.frozen.out out (e ▸ (.refl : Home v O t t))
  rw [D.aside np nm]
  exact U.bare _ (by simp [np,nm,nt])

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem shift_left (eq : σ s = p) (sc : Slide v O t A B s Q) :
    ∃ τ, Pose v O p t m Q H B τ := by
  obtain ⟨ρ,pin,he⟩ := sc.route
  refine ⟨ρ.trans σ,?_,pin.trans D.frozen,sc.rest D.home,D.more.trans sc.better,sc.stable⟩
  rw [he]
  funext i
  change Function.update A s Q (ρ i) = board O p t m Q (O t) H (σ (ρ i))
  by_cases sj : ρ i = s
  · simp [sj,eq,board]
  have np : σ (ρ i) ≠ p := fun e => sj (σ.injective (e.trans eq.symm))
  simp only [Function.update_of_ne sj,D.mounts,Function.comp_apply,board,ite_eq_right np]

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem shift_right (U : PaidThree v C {p,t,m} O) (eq : σ s = m) (sc : Slide v O t A B s Q) :
    ∃ τ, Pose v O p t m P Q B τ := by
  obtain ⟨ρ,pin,he⟩ := sc.route
  obtain ⟨_,pm,tm⟩ := distinct U
  refine ⟨ρ.trans σ,?_,pin.trans D.frozen,sc.rest D.home,D.more.trans sc.better,sc.stable⟩
  rw [he]
  funext i
  change Function.update A s Q (ρ i) = board O p t m P (O t) Q (σ (ρ i))
  by_cases sj : ρ i = s
  · simp [sj,eq,board,pm.symm,tm.symm]
  have nm : σ (ρ i) ≠ m := fun e => sj (σ.injective (e.trans eq.symm))
  simp only [Function.update_of_ne sj,D.mounts,Function.comp_apply,board,ite_eq_right nm]

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem occupied (Q : Finset G) (it : i ≠ t) : board O p t m P Q H (σ i) = A i := by
  have nt : σ i ≠ t := fun e => it (σ.injective (e.trans D.frozen.hole.symm))
  simp only [D.mounts,Function.comp_apply,board,ite_eq_right nt]

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem placed (U : PaidThree v C {p,t,m} O) (Q : Finset G) :
    board O p t m P Q H (σ t) = Q := by
  simp [D.frozen.hole,board,(distinct U).1.symm]

omit [Fintype I] [Fintype G] in
theorem old_heads (U : PaidThree v C {p,t,m} O)
    (payP : Early.Guarded v O P) (payH : Early.Guarded v O H)
    (j : I) (_jt : j ≠ t) : Early.Guarded v O (A j) := by
  by_cases h' : σ j = p
  · rw [D.left h'];exact payP
  by_cases h'' : σ j = m
  · rw [D.right U h''];exact payH
  rw [D.aside h' h''];exact fun i => U.efx i (σ j)

omit [Fintype G] in
/-- Shifting the old T path to a home claimant would give a genuine
joint-selector improvement on the real remounted packets. -/
theorem forbid_home (base : Selected v C rank {p,t,m} O)
    (S : Patch C P Q H)
    (payP : Early.Guarded v O P) (payQ : Early.Guarded v O Q) (payH : Early.Guarded v O H)
    (k : I) (hk : Home v O t k) : value v k Q ≤ value v k (A k) := by
  apply le_of_not_gt
  intro want
  rw [D.home k hk] at want
  obtain ⟨τ,rt⟩ := route (show Clear (Arrow v O) from base.clear) hk
  let Z := board O p t m P Q H
  have guard (i : I) : Early.Guarded v O (Z i) := by
    by_cases ip : i = p
    · simp [Z,board,ip];exact payP
    by_cases it : i = t
    · simp [Z,board,(distinct base.paid).1.symm,it];exact payQ
    by_cases im : i = m
    · simpa [Z,board,ip,it,im,(distinct base.paid).2.1.symm,(distinct base.paid).2.2.symm]
        using payH
    simpa [Z,board,ip,it,im] using (show Early.Guarded v O (O i) from fun j => base.paid.efx j i)
  have wk : Z ((τ.trans σ) k) = Q := by
    change Z (σ (τ k)) = Q
    rw [rt.endslot]
    exact D.placed base.paid Q
  have gain (i : I) : value v i (O i) ≤ value v i (Z ((τ.trans σ) i)) := by
    by_cases ik : i = k
    · subst i;rw [wk];exact want.le
    have nt : τ i ≠ t := fun eq => ik (τ.injective (eq.trans rt.endslot.symm))
    change value v i (O i) ≤ value v i (board O p t m P Q H (σ (τ i)))
    rw [D.occupied Q nt]
    by_cases eq : τ i = i
    · rw [eq];exact D.rise i
    have ht : Home v O t (τ i) := (rt.along i eq).1.tail ((rt.loose i ik).resolve_left eq)
    rw [D.home _ ht]
    exact le_of_lt ((rt.loose i ik).resolve_left eq)
  exact base.forbid (base.comparison Z (S.deck_new base.paid) guard _ gain) gain
    ⟨k,by rw [wk];exact want⟩


omit [Fintype I] [Fintype G] in
theorem full (U : PaidThree v C {p,t,m} O) (S : Parts C P Q H) :
    let Z := Function.update A t Q
    (∀ x, ∃ i, x ∈ Z i) ∧ (∀ i j x, x ∈ Z i → x ∈ Z j → i = j) := by
  have matchZ (i : I) : Function.update A t Q i = board O p t m P Q H (σ i) := by
    by_cases it : i = t
    · rw [it,D.placed U Q];simp
    rw [D.occupied Q it];exact Function.update_of_ne it _ _
  obtain ⟨cover,unique⟩ := board_real U S
  constructor
  · intro x
    obtain ⟨j,hj⟩ := cover x
    exact ⟨σ.symm j,by rw [matchZ,Equiv.apply_symm_apply];exact hj⟩
  intro i j x hi hj
  rw [matchZ] at hi hj
  exact σ.injective (unique _ _ x hi hj)

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem core_slots (U : PaidThree v C {p,t,m} O) (i : I)
    (hc : Function.update A t Q i ⊆ C) :
    i = σ.symm p ∨ i = t ∨ i = σ.symm m := by
  by_cases it : i = t
  · exact Or.inr (Or.inl it)
  rw [Function.update_of_ne it] at hc
  by_cases ip : σ i = p
  · exact Or.inl (σ.eq_symm_apply.mpr ip)
  by_cases im : σ i = m
  · exact Or.inr (Or.inr (σ.eq_symm_apply.mpr im))
  have nt : σ i ≠ t := fun e => it (σ.injective (e.trans D.frozen.hole.symm))
  obtain ⟨q,hq,eq⟩ := U.bare (σ i) (by simp [ip,nt,im])
  exact False.elim (hq (hc (by rw [D.aside ip im,eq];simp)))

omit [Fintype I] [Fintype G] in
theorem terminal (nn : ∀ i g, 0 ≤ v i g) (U : PaidThree v C {p,t,m} O)
    (S : Parts C P Q H)
    (payP : Early.Guarded v O P) (payH : Early.Guarded v O H)
    (payQ : Early.Guarded v A Q) (start : ∃ i, value v i (O i) ≤ value v i Q) :
    Terminal v (Function.update A t Q) t := by
  obtain ⟨cover,unique⟩ := D.full U S
  refine ⟨cover,unique,?_,?_⟩
  · intro i hi j x hx
    rw [Function.update_of_ne hi]
    by_cases jt : j = t
    · rw [jt,Function.update_self] at hx ⊢
      exact payQ i x hx
    rw [Function.update_of_ne jt] at hx ⊢
    exact (D.old_heads U payP payH j jt i x hx).trans (D.rise i)
  obtain ⟨i,hi⟩ := start
  refine ⟨i,?_⟩
  intro j x hx
  rw [Function.update_self]
  by_cases jt : j = t
  · rw [jt,Function.update_self]
    exact mono_value nn i (erase_subset _ _)
  rw [Function.update_of_ne jt] at hx ⊢
  exact (D.old_heads U payP payH j jt i x hx).trans hi

end Pose

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem original : Pose v O p t m (O p) (O m) O (Equiv.refl I) := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl,fun _ => Or.inl rfl,settled_start L.trial.clear t⟩
  funext i
  change O i = board O p t m (O p) (O t) (O m) i
  unfold board
  split_ifs with e e' e'' <;> simp_all only

end TwoLow

#print axioms Pose.forbid_home
#print axioms Pose.terminal
#print axioms Pose.shift_left

end
end EFXNPlusFive.CommonTopMenu
