import EFXNPlusFive.CommonRemount

/-!
# The first label of a lexicographic one-slot remount is private [1462]

Non-root moves belong to a single original path, proved by removing the
bad vertices in an acyclic graph rather than assuming a decomposition of
a symmetric difference. If anyone else wanted its first slot, splice a
detour into the *winning* permutation, keeping every other changed row
at its winning receipt. Only the root may lose relative to that receipt.
-/
namespace EFXNPlusFive.CommonJoint

open Finset Early
open EFXNPlusFive.Quartet (Walk Clear)
variable {I G : Type*} [Fintype I] [DecidableEq I] {v : I → G → ℝ} {B : I → Finset G}
  {p j k : I} {X : I → Prop} {D : Finset G → Prop}
  {T : Finset G} {σ : Equiv.Perm I}

theorem Mount.chain (s : Mount v B p X D T σ) (clr : Clear (Arc v B))
    (jp : j ≠ p) (move : σ j ≠ j) :
    σ p ≠ p ∧ Walk (Arc v B) (σ p) j := by
  classical
  by_contra no
  let S := univ.filter (fun i => i ≠ p ∧ σ i ≠ i ∧
      ¬ (σ p ≠ p ∧ Walk (Arc v B) (σ p) i))
  have mem (i : I) : i ∈ S ↔ i ≠ p ∧ σ i ≠ i ∧
      ¬ (σ p ≠ p ∧ Walk (Arc v B) (σ p) i) := by simp only [S,mem_filter,mem_univ,true_and]
  obtain ⟨i,hi,src⟩ := clr S ⟨j,(mem j).mpr ⟨jp,move,no⟩⟩
  obtain ⟨ip,moved,miss⟩ := (mem i).mp hi
  let l := σ.symm i
  have eq : σ l = i := σ.apply_symm_apply i
  have lp : l ≠ p := by
    intro e
    have h : σ p = i := e ▸ eq
    exact miss ⟨h ▸ ip,by rw [h]⟩
  have lm : σ l ≠ l := fun e => moved (by rw [← eq,e]; exact e)
  have off : σ l ≠ p := eq.symm ▸ ip
  have edge : Arc v B l i := by simpa only [eq] using s.strict l lm off
  apply src l _ edge
  exact (mem l).mpr ⟨lp,lm,fun h => miss ⟨h.1,h.2.tail edge⟩⟩

/-- The entry point and the incoming closure hypotheses concern only
the original graph. No sourcehood on the temporary assignment is used. -/
theorem Chosen.private_first (s : Chosen v B p X D T σ) (clr : Clear (Arc v B))
    (xp : X p) (closed : ∀ i j, X j → Walk (Arc v B) i j → X i)
    (origin : ∀ i, X i → Walk (Arc v B) p i) (positive : σ p ≠ p)
    (k : I) (kp : k ≠ p) : value v k (B (σ p)) ≤ value v k (B k) := by
  apply le_of_not_gt
  intro bid
  have edge : Arc v B k (σ p) := bid
  have xk := closed k _ (s.stays p xp) (.single edge)
  have stationary (i : I) (ip : i ≠ p) (ik : Walk (Arc v B) i k) : σ i = i := by
    by_contra moved
    exact Quartet.no_loop clr ((s.chain clr ip moved).2.trans ik) edge
  obtain ⟨ρ,hρ⟩ := Quartet.route clr (origin k xk)
  let τ := ρ.trans σ
  have endk : τ k = σ p := congrArg σ hρ.endslot
  have fixedk : σ k = k := stationary k kp .refl
  have strictk : value v k (B k) < value v k (seated B p T τ k) := by
    have off : τ k ≠ p := fun e => positive (endk.symm.trans e)
    rwa [seated_off off,endk]
  have changed (i : I) (moved : ρ i ≠ i) :
      value v i (B i) < value v i (seated B p T τ i) := by
    by_cases h : i = k
    · exact h.symm ▸ strictk
    have rip : ρ i ≠ p := fun e => h (ρ.injective (e.trans hρ.endslot.symm))
    have nextMove : ρ (ρ i) ≠ ρ i := fun e => moved (ρ.injective e)
    have same : τ i = ρ i := stationary _ rip (hρ.along _ nextMove).2
    have off : τ i ≠ p := fun e => rip (same.symm.trans e)
    rw [seated_off off,same]
    exact (hρ.loose i h).resolve_left moved
  have new : Mount v B p X D T τ := by
    refine ⟨s.ok,?_,?_⟩
    · intro i out
      have same : ρ i = i := by
        by_contra moved
        exact out (closed _ _ xk (hρ.along _ moved).2)
      exact (congrArg σ same).trans (s.fixed i out)
    intro i
    by_cases same : ρ i = i
    · have eq : τ i = σ i := congrArg σ same
      simp only [seated,eq]
      exact s.change i
    exact .inr (changed i same)
  apply s.forbid new
  · intro i ip
    by_cases same : ρ i = i
    · have eq : τ i = σ i := congrArg σ same
      simp only [seated,eq,le_refl]
    have old : σ i = i := stationary i ip (hρ.along _ same).2
    have off : σ i ≠ p := fun e => ip (old.symm.trans e)
    rw [seated_off off,old]
    exact (changed i same).le
  refine ⟨k,?_⟩
  have off : σ k ≠ p := fun e => kp (fixedk.symm.trans e)
  rw [seated_off off,fixedk]
  exact strictk

#print axioms Chosen.private_first
end EFXNPlusFive.CommonJoint
