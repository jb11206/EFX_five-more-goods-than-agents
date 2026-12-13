import EFXNPlusFive.CommonJoint
import Mathlib.Data.Fintype.Prod

/-!
# One changing slot on a closed side of the strict graph

A remount changes the physical packet in slot p and permutes slots only
on X. Unmoved slots have their old price and every genuine change must
beat its old floor strictly. This strict domain saves a later use of
subset-genericity. All comparisons are on the actual named assignment.
-/
namespace EFXNPlusFive.CommonJoint

open Finset Early
open EFXNPlusFive.Quartet (Walk Clear Route)
variable {I G : Type*} [DecidableEq I] {v : I → G → ℝ} {B : I → Finset G}
  {p j k r : I} {X : I → Prop} {D : Finset G → Prop}
  {T U : Finset G} {σ τ : Equiv.Perm I}

/-- Only the change of slot p is physical. All other slots retain their
actual packet, including when they move to a different row. -/
def seated (B : I → Finset G) (p : I) (T : Finset G) (σ : Equiv.Perm I) (i : I) :=
  swapIn B p T (σ i)

theorem seated_at (h : σ k = p) : seated B p T σ k = T := by
  simp [seated,h]

theorem seated_off (h : σ k ≠ p) : seated B p T σ k = B (σ k) :=
  swapIn_off T h

def OnSide (X : I → Prop) (R : I → I → Prop) (i j : I) : Prop :=
  X i ∧ X j ∧ R i j

omit [DecidableEq I] in
theorem OnSide.forward {R : I → I → Prop}
    (path : Walk (OnSide X R) r j) (hr : X r) : X j := by
  cases path with
  | refl => exact hr
  | tail _ e => exact e.2.1

omit [DecidableEq I] in
theorem OnSide.backward {R : I → I → Prop}
    (path : Walk (OnSide X R) r j) (hj : X j) : X r := by
  induction path with
  | refl => exact hj
  | tail _ e ih => exact ih e.1

structure Mount (v : I → G → ℝ) (B : I → Finset G) (p : I)
    (X : I → Prop) (D : Finset G → Prop) (T : Finset G) (σ : Equiv.Perm I) : Prop where
  ok : D T
  fixed : ∀ i, ¬ X i → σ i = i
  change : ∀ i, (σ i = i ∧ i ≠ p) ∨ value v i (B i) < value v i (seated B p T σ i)

namespace Mount
variable (s : Mount v B p X D T σ)
include s

theorem gain (i : I) : value v i (B i) ≤ value v i (seated B p T σ i) := by
  rcases s.change i with ⟨e,n⟩|h
  · simp [seated,swapIn,e,n]
  exact h.le

theorem buyer (hk : σ k = p) : value v k (B k) < value v k T := by
  have bid := (s.change k).resolve_left (fun h => h.2 (h.1.symm.trans hk))
  rwa [seated_at hk] at bid

theorem strict (i : I) (move : σ i ≠ i) (off : σ i ≠ p) : Arc v B i (σ i) := by
  have bid := (s.change i).resolve_left (fun h => move h.1)
  rwa [seated_off off] at bid

theorem stays (i : I) (hi : X i) : X (σ i) := by
  by_contra out
  exact out ((σ.injective (s.fixed _ out)).symm ▸ hi)

theorem pre (i : I) (hi : X (σ i)) : X i := by
  by_contra out
  exact out (s.fixed _ out ▸ hi)

end Mount

variable [Fintype I]

/-- The local order puts p last, independently of the original order. -/
structure Chosen (v : I → G → ℝ) (B : I → Finset G) (p : I)
    (X : I → Prop) (D : Finset G → Prop) (T : Finset G) (σ : Equiv.Perm I) : Prop
    extends Mount v B p X D T σ where
  priority : ∃ f : I → ℕ, (∀ i, f i ≤ f p) ∧
    PriorityMax f (fun q : Finset G × Equiv.Perm I => fun i => value v i (seated B p q.1 q.2 i))
      (fun q => Mount v B p X D q.1 q.2) (T,σ)

theorem choose_mount [Fintype G] (start : ∃ T σ, Mount v B p X D T σ) :
    ∃ T σ, Chosen v B p X D T σ := by
  classical
  obtain ⟨T,σ,s⟩ := start
  obtain ⟨f,inj,last⟩ := priority_last p
  obtain ⟨⟨U,τ⟩,k,best⟩ := exists_priorityMax f inj
    (fun q : Finset G × Equiv.Perm I => fun i => value v i (seated B p q.1 q.2 i))
    (fun q => Mount v B p X D q.1 q.2) ⟨(T,σ),s⟩
  exact ⟨U,τ,k,f,last,best⟩

/-- A path to an original strict buyer mounts a legal ticket without
any auxiliary tie assumption. -/
theorem mount_of_path (clr : Clear (Arc v B)) (ok : D T)
    (path : Walk (Arc v B) p k) (side : ∀ i, Walk (Arc v B) i k → X i)
    (want : value v k (B k) < value v k T) : ∃ σ, Mount v B p X D T σ := by
  obtain ⟨σ,hσ⟩ := Quartet.route clr path
  refine ⟨σ,ok,?_,?_⟩
  · intro i out
    by_contra move
    exact out (side i (hσ.along i move).2)
  intro i
  by_cases eq : i = k
  · subst i
    right
    rwa [seated_at hσ.endslot]
  have ip : σ i ≠ p := fun e => eq (σ.injective (e.trans hσ.endslot.symm))
  rcases hσ.loose i eq with he|he
  · exact .inl ⟨he,fun h => ip (he.trans h)⟩
  exact .inr (by rw [seated_off ip]; exact he)

namespace Chosen
variable (s : Chosen v B p X D T σ)
include s

omit [Fintype I] in
theorem forbid (new : Mount v B p X D U τ)
    (gain : ∀ i, i ≠ p → value v i (seated B p T σ i) ≤ value v i (seated B p U τ i))
    (strict : ∃ i, value v i (seated B p T σ i) < value v i (seated B p U τ i)) :
    False := by
  obtain ⟨f,last,best⟩ := s.priority
  obtain ⟨i,hi⟩ := strict
  obtain ⟨j,hj,less⟩ := best (U,τ) new i hi
  have ne : j ≠ p := by
    rintro rfl
    exact not_lt_of_ge (last i) hj
  exact not_lt_of_ge (gain j ne) less

/-- An allowed strict rotation on X respects the original floors, so
the changed graph, not just the original graph, is acyclic. -/
theorem clear : Clear (OnSide X (Arc v (seated B p T σ))) := by
  apply Quartet.clear_of_no_rotation
  intro ρ step changed
  let τ := ρ.trans σ
  have eq (i : I) : seated B p T τ i = seated B p T σ (ρ i) := rfl
  have more (i : I) : value v i (seated B p T σ i) ≤ value v i (seated B p T τ i) := by
    rw [eq]
    rcases step i with h|h
    · rw [h]
    exact le_of_lt h.2.2
  have new : Mount v B p X D T τ := by
    refine ⟨s.ok,?_,?_⟩
    · intro i out
      have hf := (step i).resolve_right (fun e => out e.1)
      exact (congrArg σ hf).trans (s.fixed _ out)
    intro i
    rw [eq]
    rcases step i with f|edge
    · rw [show τ i = σ i from congrArg σ f,f]
      exact s.change i
    exact .inr ((s.gain i).trans_lt edge.2.2)
  obtain ⟨i,h⟩ := changed
  exact s.forbid new (fun i _ => more i) ⟨i,by rw [eq]; exact h.2.2⟩

/-- A path starting at the present ticket holder cannot terminate at a
strict current buyer of *any* other admissible ticket. -/
theorem switch_forbidden (hr : σ r = p) (xr : X r) (ok : D U)
    (path : Walk (OnSide X (Arc v (seated B p T σ))) r k) :
    value v k U ≤ value v k (seated B p T σ k) := by
  apply le_of_not_gt
  intro want
  obtain ⟨ρ,hρ⟩ := Quartet.route s.clear path
  let τ := ρ.trans σ
  have endk : τ k = p := (congrArg σ hρ.endslot).trans hr
  have other (i : I) (ne : i ≠ k) : seated B p U τ i = seated B p T σ (ρ i) := by
    have np : τ i ≠ p := fun e => ne (τ.injective (e.trans endk.symm))
    rw [seated_off np,seated_off (show σ (ρ i) ≠ p from np)]
    rfl
  have change (i : I) : (τ i = σ i ∧ seated B p U τ i = seated B p T σ i) ∨
      value v i (seated B p T σ i) < value v i (seated B p U τ i) := by
    by_cases ne : i = k
    · subst i
      right
      rwa [seated_at endk]
    rw [other i ne]
    rcases hρ.loose i ne with e|e
    · exact .inl ⟨congrArg σ e,by rw [e]⟩
    exact .inr e.2.2
  have new : Mount v B p X D U τ := by
    refine ⟨ok,?_,?_⟩
    · intro i out
      have hf : ρ i = i := by
        by_contra n
        exact out (OnSide.forward (hρ.along _ n).1 xr)
      exact (congrArg σ hf).trans (s.fixed _ out)
    intro i
    rcases change i with ⟨e,e'⟩|more
    · rw [e,e']; exact s.change i
    exact .inr ((s.gain i).trans_lt more)
  apply s.forbid new
  · intro i _
    rcases change i with ⟨_,e⟩|more
    · rw [e]
    exact more.le
  exact ⟨k,by rwa [seated_at endk]⟩

end Chosen
#print axioms choose_mount
#print axioms Chosen.clear
#print axioms Chosen.switch_forbidden
end EFXNPlusFive.CommonJoint
