import EFXNPlusFive.CommonInnerGSweep

/-! The restricted two-pair winner buys the two guarded G heads of
the alternate. Its actual enlargement uses the same physical holder,
clears left cycles, and retains the private first label at p. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach CommonOutside
variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A B : I → Finset G} {C U : Finset G}
variable {p t m k : I} {rank : I → ℕ} {h u g y c e z x w : G} {σ : Equiv.Perm I}

namespace TwoLow
variable (s : TwoLow v C rank O p t m h u g)
include s

theorem g_paid_admitted (pose : Pose v O p t m {y,g} (O m) A σ)
    (pe : O p = {c,e}) (ne : c ≠ e) (yt : y ∈ O t) (hm : Home v O t m)
    (hk : Home v O t k) (bid : value v k (O k) < value v k {c,u})
    (bare : A p = {z}) (zC : z ∉ C) (priv : ∀ i, i ≠ p → v i z ≤ value v i (O i))
    (best : ∀ Q B τ, Pose v O p t m Q (O m) B τ → B p = {z} →
      (∃ x ∈ U, Q = {x,g}) →
      ¬ (Rise v A B ∧ ∃ j, value v j (A j) < value v j (B j))) :
    ∀ x ∈ U, x ∈ O t → Whole v A {x,g} := by
  intro x xu xt
  by_cases xy : x = y
  · subst x
    exact s.g_self_paid pose pe ne yt hm hk bid bare zC priv
  intro i
  by_cases it : Home v O t i
  · rw [pose.home i it]
    exact s.shut_x xt i it
  by_cases ip : i = p
  · subst i
    exact (s.no_p_g xt).trans (pose.rise p)
  exact s.g_admitted_other_paid pose pe ne yt xt xy hm hk bid bare zC priv
    (fun B τ p b => best {x,g} B τ p b ⟨x,xu,rfl⟩) i
    ⟨it,ip,fun eq => it (eq.symm ▸ hm)⟩

/-- Directly add the physical third label to the current G receipt,
not to a notional old bundle. The two paid G heads and the old T head
become the three deletion tests of this exact installed triple. -/
theorem g_grow (pose : Pose v O p t m {y,g} (O m) A σ)
    (hm : Home v O t m) (bare : A p = {z}) (zC : z ∉ C)
    (priv : ∀ i, i ≠ p → v i z ≤ value v i (O i))
    (yt : y ∈ O t) (xt : x ∈ O t) (xy : x ≠ y)
    (payY : Whole v A {y,g}) (payX : Whole v A {x,g}) :
    ∃ B τ, Pose v O p t m (insert x {y,g}) (O m) B τ ∧ B p = {z} ∧
      Early.Guarded v A (insert x {y,g}) ∧ Early.Guarded v B (insert x {y,g}) ∧
      Rise v A B ∧ ∃ i, value v i (A i) < value v i (B i) := by
  classical
  have pout : ¬ Home v O t p := fun path => (distinct s.paid).1 (s.psource.no_entry path).symm
  let l := σ.symm p
  have lp : σ l = p := σ.apply_symm_apply _
  have lOut : ¬ Home v O t l := fun hi => pout (((pose.frozen _ hi).symm.trans lp) ▸ hi)
  have xC := (s.paid.active t (by simp)).2 xt
  have yC := (s.paid.active t (by simp)).2 yt
  have gC := s.spare.mem
  have xg : x ≠ g := fun e => s.spare.free t (e ▸ xt)
  have yg : y ≠ g := fun e => s.spare.free t (e ▸ yt)
  have qC : ({y,g} : Finset G) ⊆ C := by simp [insert_subset,yC,gC]
  have nx : x ∉ ({y,g} : Finset G) := by simp [xy,xg]
  have lr : l ≠ p := fun e => zC (qC (show z ∈ ({y,g} : Finset G) from
    ((pose.left lp).symm.trans (e.symm ▸ bare)) ▸ mem_singleton_self _))
  have strict : value v l (A l) < value v l (insert x {y,g}) := by
    rw [pose.left lp]
    simp only [value,sum_insert nx]
    exact lt_add_of_pos_left _ (s.trial.pos l x xC)
  have basePair (i : I) : value v i {x,y} ≤ value v i (A i) :=
    (mono_value s.trial.nn i (insert_subset xt (singleton_subset_iff.mpr yt))).trans
      ((s.tsource i).trans (pose.rise i))
  have before : Early.Guarded v A (insert x {y,g}) := by
    intro i
    refine pad_heads s.trial.nn (card_pair yg) (payY i) ?_
    intro v' vm
    rcases mem_insert.mp vm with rfl|eq
    · simpa [pair_comm] using basePair i
    have eg := mem_singleton.mp eq
    rw [eg,pair_comm]
    exact payX i
  obtain ⟨B,step⟩ := give pose.clear (.refl : Walk (Away v O t A) l l) lOut strict
  obtain ⟨τ,mount⟩ := pose.shift_left lp step
  have seat := s.slide_private pose hm qC lr bare priv step
  exact ⟨B,τ,mount,seat,before,fun i => Heads.raise (before i) (step.better.rise i),
    step.better.rise,step.improved⟩

end TwoLow
#print axioms TwoLow.g_paid_admitted
#print axioms TwoLow.g_grow
end EFXNPlusFive.CommonTopMenu
