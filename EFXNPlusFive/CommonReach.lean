import EFXNPlusFive.CommonJoint

/-!
# Reachability with physical rematching witnesses

A reached slot is not merely a member of a Hall obstruction. It comes
with a permutation freeing that exact slot, fixing all unreached slots,
and paying every other row. The witnesses are available for a later
change of threshold even when directed cycles are present.
-/
namespace EFXNPlusFive.CommonReach
open Finset CommonTopRepair CommonJoint
open EFXNPlusFive.Quartet (Walk Clear)
variable {I G : Type*} [Fintype I]
  {P : I → I → Prop} {Y : I → Prop} {d j i l : I} {X : Finset I}

/-- Allowed rows Y include the hole d. Seats outside Y are never moved. -/
structure Opened (P : I → I → Prop) (Y : I → Prop) (d : I) (X : Finset I) : Prop where
  start : d ∈ X
  region : ∀ i ∈ X, Y i
  paths : ∀ j ∈ X, ∃ σ : Equiv.Perm I, σ d = j ∧
    (∀ i, i ≠ d → P i (σ i)) ∧ ∀ i, i ∉ X → σ i = i

structure Reach (P : I → I → Prop) (Y : I → Prop) (d : I) (X : Finset I) : Prop
    extends Opened P Y d X where
  closed : ∀ j ∈ X, ∀ i, Y i → P i j → i ∈ X ∧ i ≠ d

theorem create (P : I → I → Prop) (Y : I → Prop) (d : I) (yd : Y d)
    (seats : ∀ i, i ≠ d → P i i)
    (no : ∀ σ : Equiv.Perm I, (∀ i, P i (σ i)) → False) :
    ∃ X, Reach P Y d X := by
  classical
  let candidates := univ.filter (Opened P Y d)
  have init : ({d} : Finset I) ∈ candidates := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,mem_singleton_self _,?_,?_⟩
    · intro i hi; rwa [mem_singleton.mp hi]
    intro j hj
    exact ⟨Equiv.refl _,(mem_singleton.mp hj).symm,seats,fun _ _ => rfl⟩
  obtain ⟨S,hS,maximum⟩ := exists_max_image candidates Finset.card ⟨_,init⟩
  have curr := (mem_filter.mp hS).2
  refine ⟨S,curr,?_⟩
  intro j hj i yi edge
  obtain ⟨σ,free,paid,pin⟩ := curr.paths j hj
  have id' : i ≠ d := by
    intro eq
    subst i
    apply no σ
    intro k
    by_cases kd : k = d
    · rwa [kd,free]
    exact paid k kd
  refine ⟨?_,id'⟩
  by_contra out
  have enlarge : insert i S ∈ candidates := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,mem_insert_of_mem curr.start,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with eq|inS
      · exact eq.symm ▸ yi
      exact curr.region _ inS
    intro k hk
    rcases mem_insert.mp hk with eq|inS
    · subst k
      let τ := (Equiv.swap d i).trans σ
      refine ⟨τ,by simp [τ,pin i out],?_,?_⟩
      · intro a ad
        by_cases ai : a = i
        · simpa only [τ,Equiv.trans_apply,ai,Equiv.swap_apply_right,free] using edge
        rw [show τ a = σ a by simp [τ,Equiv.swap_apply_of_ne_of_ne ad ai]]
        exact paid a ad
      intro a an
      have ai : a ≠ i := fun e => an (by simp [e])
      have ad : a ≠ d := fun e => an (by rw [e]; exact mem_insert_of_mem curr.start)
      simp [τ,Equiv.swap_apply_of_ne_of_ne ad ai,pin a (fun h => an (mem_insert_of_mem h))]
    obtain ⟨ρ,endk,prices,fixed⟩ := curr.paths k inS
    exact ⟨ρ,endk,prices,fun a h => fixed a (fun ha => h (mem_insert_of_mem ha))⟩
  have le := maximum _ enlarge
  rw [card_insert_of_notMem out] at le
  omega

variable [DecidableEq G] {v : I → G → ℝ} {A B : I → Finset G} {h : G}
  {D : Finset G}

/-- Only a single possible triple D and the terminal packet A d may
expose a head dearer than the highest active atom. -/
def Can (v : I → G → ℝ) (h : G) (D : Finset G) (A : I → Finset G)
    (d i j : I) : Prop :=
  v i h ≤ value v i (A j) ∧ Heads v i D (value v i (A j)) ∧ Heads v i (A d) (value v i (A j))

namespace Reach
variable (s : Reach (Can v h D A d) Y d X)
include s

omit [Fintype I] in
theorem pull (nn : ∀ i z, 0 ≤ v i z) (yi : Y i) (hj : j ∈ X)
    (high : v i h ≤ value v i (A j))
    (cover : Heads v i D (value v i (A j)) ∨ ∃ l ∈ X, A l = D) :
    i ∈ X ∧ i ≠ d := by
  obtain ⟨a,ha,best⟩ := exists_max_image X (fun l => value v i (A l)) ⟨j,hj⟩
  apply s.closed _ ha _ yi
  refine ⟨high.trans (best _ hj),?_,fun z _ =>
    (mono_value nn i (erase_subset z (A d))).trans (best _ s.start)⟩
  intro z hz
  rcases cover with old|⟨k,hk,eq⟩
  · exact (old z hz).trans (best _ hj)
  rw [← eq]
  exact (mono_value nn i (erase_subset z (A k))).trans (best _ hk)

omit [Fintype I] in
/-- All old home rows except the hole are unchanged, so a reached
eligible packet there propagates all the way back to the hole. -/
theorem excludes (nn : ∀ i z, 0 ≤ v i z)
    (region : ∀ l, Walk (Arc v B) d l → Y l)
    (held : ∀ l, Walk (Arc v B) d l → l ≠ d → A l = B l)
    (paid : ∀ l, Walk (Arc v B) d l →
      v l h ≤ value v l (B l) ∧ Heads v l D (value v l (B l)))
    (home : Walk (Arc v B) d i) (hi : i ∈ X) (id' : i ≠ d) : False := by
  induction home with
  | refl => exact id' rfl
  | @tail a b da ab ih =>
    have above : value v a (B a) ≤ value v a (A b) := by
      rw [held b (da.tail ab) id']
      exact le_of_lt ab
    obtain ⟨cap,heads⟩ := paid a da
    obtain ⟨ha,ne⟩ := s.pull nn (region a da) hi (cap.trans above)
      (.inl (fun z hz => (heads z hz).trans above))
    exact ih ha ne

end Reach

#print axioms create
#print axioms Reach.excludes
end EFXNPlusFive.CommonReach
