import EFXNPlusFive.CommonPrepad

/-!
# The full retained-pair terminal

The only non-atomic deletion prices are those of the current P and
the actual omitted pool Q. Their specific receipts and the source
of the P prices are passed to the retained-pair count.
-/
namespace EFXNPlusFive.CommonReach
open Finset CommonTopMenu CommonTopRepair CommonJoint
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {C P Q M : Finset G} {O A B : I → Finset G}
  {h x z : G} {p d m s i k : I} {rank : I → ℕ} {σ : Equiv.Perm I}

namespace Setup
variable (a : Setup v C rank O p d m h)
include a

theorem no_full (all : ∀ y, ∃ i, y ∈ B i)
    (unique : ∀ i j y, y ∈ B i → y ∈ B j → i = j)
    (sh : ∀ j, B j = P ∨ B j = B s ∨ B j = O m ∨ ∃ y, B j = {y})
    (τ : Equiv.Perm I) (pay : ∀ i, Can v h P B s i (τ i)) : False := by
  apply a.state.no
  apply exists_efx_of_bundles v (B ∘ τ)
  · intro y
    obtain ⟨i,hi⟩ := all y
    exact ⟨τ.symm i,by simpa using hi⟩
  · exact fun i j y hi hj => τ.injective (unique _ _ y hi hj)
  intro i j
  change Heads v i (B (τ j)) (value v i (B (τ i)))
  obtain ⟨atom,ph,qh⟩ := pay i
  rcases sh (τ j) with e|e|e|⟨y,e⟩
  · rw [e];exact ph
  · rw [e];exact qh
  · rw [e];exact fun g hg => (a.M_heads i g hg).trans atom
  rw [e];exact bare_heads ((a.state.nn i h).trans atom)

theorem full_low (pose : Pose v O p d m P (O m) A σ)
    (parts : Parts C P Q (O m)) (paidP : Early.Guarded v A P)
    (paidQ : Early.Guarded v A Q)
    (seed : ∃ i, v i h ≤ value v i Q ∧ Heads v i P (value v i Q))
    (history : Early.Guarded v O P ∨ ∃ V, Prior v C P h O d V) :
    ∀ k, Home v O d k → value v k P < v k h ∧ value v k Q < v k h := by
  let F := Function.update A d Q
  have take : F d = Q := Function.update_self ..
  have keep (i : I) (ne : i ≠ d) : F i = A i := Function.update_of_ne ne _ _
  obtain ⟨all,unique⟩ := pose.full a.state.paid parts
  have tr := pose.trident a.state.paid Q
  have eq : σ.symm m = m := (σ.eq_symm_apply.mpr (pose.frozen m a.inside)).symm
  rw [eq] at tr
  have sh (j : I) : F j = P ∨ F j = F d ∨ F j = O m ∨ ∃ y, F j = {y} := by
    by_cases jd : j = d
    · exact .inr (.inl (congrArg F jd))
    rw [keep _ jd]
    rcases a.shape pose j jd with e|e
    · exact .inl e
    exact .inr (.inr e)
  have r : Retained v C rank O p d m h F P (σ.symm p) d := by
    refine ⟨a.state,a.top.label,a.inside,fun i hi ne => (keep i ne).trans (pose.home i hi),
      ?_,unique,?_,a.no_full all unique sh,?_,tr.left,?_,history⟩
    · intro i hi
      rw [← pose.home i hi]
      exact paidP i
    · intro i ne
      unfold Can
      rw [keep i ne,take]
      exact ⟨(a.cap i).trans (pose.rise i),paidP i,paidQ i⟩
    · obtain ⟨i,high,heads⟩ := seed
      refine ⟨i,?_⟩
      unfold Can
      rw [take]
      exact ⟨high,heads,self_heads a.state.nn _ _⟩
    intro j hj
    rcases tr.core j hj with e|e|e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    exact .inl e
  intro k hk
  obtain ⟨lo,mid,_⟩ := r.low k hk
  exact ⟨lo,by rwa [take] at mid⟩

end Setup
#print axioms Setup.full_low
end EFXNPlusFive.CommonReach
