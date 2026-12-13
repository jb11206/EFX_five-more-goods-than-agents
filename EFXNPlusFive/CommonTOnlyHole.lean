import EFXNPlusFive.CommonInnerGExit

/-! Single missing seat in the t-only region [1361]. Reached bare
packets have their distinct original holders there. The new terminal
itself repairs any failure of those old thresholds; a missed vacancy
would therefore produce a real bare source in the original graph. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset Quartet CommonTopRepair CommonJoint CommonReach

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype I]
variable {v : I → G → ℝ} {O A : I → Finset G} {C D : Finset G} {h : G} {d : I} {Y : I → Prop}

structure OneHole (v : I → G → ℝ) (O A : I → Finset G) (C D : Finset G)
    (h : G) (d : I) (Y : I → Prop) : Prop where
  nn : ∀ i g, 0 ≤ v i g
  inside : Y d
  pay : ∀ i, i ≠ d → Can v h D A d i i
  unique : ∀ i j, Y i → Y j → ∀ x, x ∈ A i → x ∈ A j → i = j
  core : ∀ i, Y i → A i ⊆ C → i = d
  old : ∀ j, Y j → ¬ A j ⊆ C →
    ∃ i z, Y i ∧ z ∈ A j ∧ z ∉ C ∧ O i = {z}
  cap : ∀ i, Y i → v i h ≤ value v i (O i)
  paid : ∀ i, Y i → Heads v i D (value v i (O i))
  clr : Clear (OnSide Y (Arc v O))
  nonBare : ∀ i z, Y i → z ∉ C → O i = {z} →
    (∀ j, Y j → value v j (O i) ≤ value v j (O j)) → False
  reaches : ∃ i, Y i ∧ Can v h D A d i d

namespace OneHole
variable (s : OneHole v O A C D h d Y)
include s

theorem fill : ∃ τ : Equiv.Perm I,
    (∀ i, ¬ Y i → τ i = i) ∧ (∀ i, Can v h D A d i (τ i)) := by
  classical
  by_contra no
  let Edge (i j : I) := Can v h D A d i j ∧ (¬ Y i → j = i)
  have fail (τ : Equiv.Perm I) (ok : ∀ i, Edge i (τ i)) : False :=
    no ⟨τ,fun i => (ok i).2,fun i => (ok i).1⟩
  obtain ⟨X,r'⟩ := create Edge Y d s.inside
    (fun i ne => ⟨s.pay i ne,fun _ => rfl⟩) fail
  have r : Reach (Can v h D A d) Y d X := by
    refine ⟨⟨r'.start,r'.region,?_⟩,?_⟩
    · intro j hj
      obtain ⟨τ,atj,price,fixed⟩ := r'.paths j hj
      exact ⟨τ,atj,fun i ne => (price i ne).1,fixed⟩
    intro j hj i hi price
    exact r'.closed j hj i hi ⟨price,fun h => (h hi).elim⟩
  have small : ¬ Two A C X := by
    rintro ⟨i,hi,j,hj,ne,ci,cj⟩
    exact ne ((s.core i (r.region i hi) ci).trans (s.core j (r.region j hj) cj).symm)
  have cmp : ScopedComparison v h C D A d Y X Y O :=
    ⟨s.nn,r,fun i hi j hj => s.unique i j (r.region i hi) (r.region j hj),
      fun _ => id,fun i hi _ => r.region i hi,
      fun j hj => s.old j (r.region j hj),s.cap,.inl s.paid⟩
  obtain ⟨i,iy,pay⟩ := s.reaches
  have start : ∃ i ∈ X, i ≠ d := ⟨i,r.closed d r.start i iy pay⟩
  obtain ⟨i,iy,source,j,hj,z,hz,zC,old⟩ := cmp.bare_source small start s.clr
  exact s.nonBare i z iy zC old source

end OneHole
#print axioms OneHole.fill
end EFXNPlusFive.CommonTopMenu
