import EFXNPlusFive.CommonTopPose
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! Actual one-ticket moves for the inside-cone unguarded reduction.
The guard bank is measured at the current remount, not silently
transported backwards to the originally selected row prices. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet EFXNPlusFive.CommonJoint EFXNPlusFive.CommonTopRepair
open scoped BigOperators

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I] [Fintype G]
variable {v : I → G → ℝ} {O A : I → Finset G} {C P H Q : Finset G}
  {rank : I → ℕ} {p t m : I} {σ : Equiv.Perm I}

omit [Fintype G] in
/-- The old t path leaves the entire opposite cone mounted as it is.
Thus current floor payment, rather than original payment, suffices
for a legal returned ticket. -/
theorem Pose.forbid_home_current (D : Pose v O p t m P H A σ)
    (base : CommonJoint.Selected v C rank {p,t,m} O)
    (S : Patch C P Q H)
    (payP : Early.Guarded v A P) (payQ : Early.Guarded v A Q)
    (payH : Early.Guarded v A H)
    (k : I) (hk : Home v O t k) : value v k Q ≤ value v k (A k) := by
  apply le_of_not_gt
  intro want
  obtain ⟨τ,rt⟩ := route (show Clear (Arrow v O) from base.clear) hk
  let Z := board O p t m P Q H
  have guard (j : I) : Early.Guarded v A (Z j) := by
    by_cases jp : j = p
    · simpa [Z,board,jp] using payP
    by_cases jt : j = t
    · simpa [Z,board,jt,(distinct base.paid).1.symm] using payQ
    by_cases jm : j = m
    · simpa [Z,board,jm,(distinct base.paid).2.1.symm,(distinct base.paid).2.2.symm] using payH
    simp only [Z,board,ite_eq_right jp,ite_eq_right jt,ite_eq_right jm]
    exact fun i y hy => (base.paid.efx i j y hy).trans (D.rise i)
  have wk : Z (σ (τ k)) = Q := by rw [rt.endslot]; exact D.placed base.paid Q
  have gain (i : I) : value v i (A i) ≤ value v i (Z (σ (τ i))) := by
    by_cases ik : i = k
    · subst i; rw [wk]; exact want.le
    have nt : τ i ≠ t := fun eq => ik (τ.injective (eq.trans rt.endslot.symm))
    change value v i (A i) ≤ value v i (board O p t m P Q H (σ (τ i)))
    rw [D.occupied Q nt]
    by_cases eq : τ i = i
    · rw [eq]
    have ih : Home v O t i := (rt.along i eq).1
    have th : Home v O t (τ i) := ih.tail ((rt.loose i ik).resolve_left eq)
    rw [D.home _ ih,D.home _ th]
    exact le_of_lt ((rt.loose i ik).resolve_left eq)
  let ρ := τ.trans σ
  have gO (i : I) : value v i (O i) ≤ value v i (Z (ρ i)) := (D.rise i).trans (gain i)
  have candidate : CommonTopRepair.Joint v C (fun i => Z (ρ i)) := by
    refine ⟨_,((S.deck_new base.paid).permute ρ).paid
      (fun i x hx => (base.paid.paid i x hx).trans (gO i)) ?_⟩
    exact fun i j x hx => (guard _ i x hx).trans (gain i)
  apply base.forbid candidate gO
  refine ⟨k,?_⟩
  change value v k (O k) < value v k (Z (σ (τ k)))
  rw [wk,← D.home k hk]
  exact want

omit [DecidableEq G] in
/-- Pick a single, physically feasible maximal L remount across all
admitted active tickets. Each candidate has the same true R receipts
and real original bare labels. Any strict active replacement within
the candidate domain contradicts this maximum. -/
theorem choose_inner
    (legal : Finset G → (I → Finset G) → Prop)
    (exist : ∃ P A σ, Pose v O p t m P H A σ ∧ legal P A) :
    ∃ P A σ, Pose v O p t m P H A σ ∧ legal P A ∧
      ∀ Q B τ, Pose v O p t m Q H B τ → legal Q B →
        ¬ (Rise v A B ∧ ∃ i, value v i (A i) < value v i (B i)) := by
  classical
  let state : Finset G × Equiv.Perm I → I → Finset G :=
    fun q => board O p t m q.1 (O t) H ∘ q.2
  let choices : Finset (Finset G × Equiv.Perm I) :=
    univ.filter fun q => Pose v O p t m q.1 H (state q) q.2 ∧ legal q.1 (state q)
  obtain ⟨P,A,σ,hP,hLA⟩ := exist
  have hA : A = state (P,σ) := hP.mounts
  have hmem : (P,σ) ∈ choices := mem_filter.mpr
    ⟨mem_univ _, by rw [← hA]; exact ⟨hP,hLA⟩⟩
  obtain ⟨q,hq,hmax⟩ := exists_max_image choices
    (fun q => ∑ i, value v i (state q i)) ⟨(P,σ),hmem⟩
  obtain ⟨_,hqPose,hqLegal⟩ := mem_filter.mp hq
  refine ⟨q.1,state q,q.2,hqPose,hqLegal,?_⟩
  intro Q B τ hB hlegal h
  have eq : B = state (Q,τ) := hB.mounts
  have hc : (Q,τ) ∈ choices := mem_filter.mpr ⟨mem_univ _,by rw [← eq]; exact ⟨hB,hlegal⟩⟩
  obtain ⟨gain,i,hi⟩ := h
  have hlt : (∑ j, value v j (state q j)) < ∑ j, value v j (B j) :=
    sum_lt_sum (fun j _ => gain j) ⟨i,mem_univ _,hi⟩
  rw [eq] at hlt
  exact (not_lt_of_ge (hmax (Q,τ) hc)) hlt

omit [Fintype G] in
/-- A proper head of the complementary pool is either already paid, or
a real exterior source supplies a guarded minimal request. The supply
slot is recorded before the path and cycle clearing move its owner. -/
theorem Pose.proper_request (D : Pose v O p t m P H A σ)
    (base : CommonJoint.Selected v C rank {p,t,m} O)
    (nn : ∀ i x, 0 ≤ v i x)
    (payP : Early.Guarded v A P) (payH : Early.Guarded v A H)
    (homeM : Home v O t m) (pool : Finset G) (sub : pool ⊆ C)
    (patch : ∀ Q ⊆ pool, 2 ≤ Q.card → Patch C P Q H) :
    Early.Guarded v A pool ∨
      ∃ Q k s B, Q ⊂ pool ∧ 2 ≤ Q.card ∧ Early.Guarded v A Q ∧
        ¬ Home v O t k ∧ value v k (A k) < value v k Q ∧
        OuterSource v O t A s ∧ Slide v O t A B s Q ∧
        (σ s = p ∨ (∃ z, z ∉ C ∧ A s = {z} ∧ Whole v A {z})) := by
  classical
  by_cases h : Early.Guarded v A pool
  · exact Or.inl h
  apply Or.inr
  unfold Early.Guarded at h
  push Not at h
  obtain ⟨j,x,hx,want⟩ := h
  obtain ⟨Q,hQ,ne,⟨k,claim⟩,guard⟩ :=
    Early.minimal_ticket nn (pool.erase x) ⟨j,want⟩
  have ss : Q ⊂ pool := Finset.ssubset_of_subset_of_ssubset hQ (erase_ssubset hx)
  have size : 2 ≤ Q.card := by
    by_contra! n
    have one : Q.card = 1 := by have := card_pos.mpr ne; omega
    obtain ⟨z,ez⟩ := card_eq_one.mp one
    have zQ : z ∈ Q := by simp [ez]
    have zC := sub (ss.le zQ)
    have floor := (base.paid.paid k z zC).trans (D.rise k)
    exact not_lt_of_ge floor (by simpa [ez,value] using claim)
  have away : ¬ Home v O t k := fun home =>
    not_lt_of_ge (D.forbid_home_current base (patch Q ss.le size) payP guard payH k home) claim
  obtain ⟨s,source,path⟩ := D.clear.source away
  obtain ⟨B,step⟩ := give D.clear path away claim
  refine ⟨Q,k,s,B,ss,size,guard,away,claim,source,step,?_⟩
  by_cases left : σ s = p
  · exact Or.inl left
  apply Or.inr
  have nm : σ s ≠ m := fun e => D.frozen.out source.1 (e.symm ▸ homeM)
  obtain ⟨z,zc,ez⟩ := D.aside_mem base.paid source.1 left nm
  exact ⟨z,zc,ez,by rw [← ez]; exact D.aside_whole source left nm⟩

omit [Fintype G] [Fintype I] [DecidableEq G] in
/-- An improvement that discharges the sole active ticket must fail
its legal-domain test if the current remount already maximises the
paid positions. This leaves the bona fide bare supply as a separate
option, never counted as an active improvement. -/
theorem Pose.at_inner_max (D : Pose v O p t m P H A σ)
    (legal : Finset G → (I → Finset G) → Prop)
    (max : ∀ Q B τ, Pose v O p t m Q H B τ → legal Q B →
      ¬ (Rise v A B ∧ ∃ i, value v i (A i) < value v i (B i)))
    {s : I} {B : I → Finset G} (left : σ s = p) (carry : Slide v O t A B s Q) :
    ¬ legal Q B := by
  intro h
  obtain ⟨τ,pose⟩ := D.shift_left left carry
  exact max Q B τ pose h ⟨carry.better.rise,carry.improved⟩

#print axioms Pose.forbid_home_current
#print axioms choose_inner
#print axioms Pose.proper_request
#print axioms Pose.at_inner_max
end EFXNPlusFive.CommonTopMenu
