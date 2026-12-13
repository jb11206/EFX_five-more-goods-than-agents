import EFXNPlusFive.CommonNoCross

/-! The one-vacancy obstruction [998], second step. A permutation of
old bare positions cannot transport the entire old m-cone into itself
while omitting the m position. The proof uses the literal advance of
a pose, not a strictness assumption on equal-valued packets. -/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}

omit [Fintype I] [Fintype G] [DecidableEq G] in
theorem Pose.aside_step (D : Pose v O p t m P H A σ) (U : PaidThree v C {p,t,m} O)
    (np : σ i ≠ p) (nm : σ i ≠ m) : Walk (Arrow v O) i (σ i) := by
  have side := D.aside np nm
  rcases D.more i with eq|more
  · obtain ⟨z,hz⟩ := (deck U).assigned i
    have same := U.unique i (σ i) z hz (by rw [← side,eq]; exact hz)
    rw [← same]
  rw [side] at more
  exact .single more

omit [Fintype G] [DecidableEq G] in
theorem Pose.vacant_reachable (D : Pose v O p t m P H A σ) (U : PaidThree v C {p,t,m} O) :
    Home v O m (σ.symm p) ∨ Home v O m (σ.symm m) := by
  classical
  by_contra neg
  have np : ¬ Home v O m (σ.symm p) := fun f => neg (Or.inl f)
  have nm : ¬ Home v O m (σ.symm m) := fun f => neg (Or.inr f)
  let Z := univ.filter (Home v O m)
  have inZ (i : I) : i ∈ Z ↔ Home v O m i := by simp [Z]
  have closed : Z.image σ ⊆ Z := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have mi := (inZ i).mp hi
    have ip : σ i ≠ p := fun f => np (by rw [← f,σ.symm_apply_apply];exact mi)
    have im : σ i ≠ m := fun f => nm (by rw [show σ.symm m = i by rw [← f,σ.symm_apply_apply]];exact mi)
    exact (inZ _).mpr (mi.trans (D.aside_step U ip im))
  have same : Z.image σ = Z := eq_of_subset_of_card_le closed
    (by rw [card_image_of_injective _ σ.injective])
  have min : m ∈ Z.image σ := by rw [same];exact (inZ _).mpr .refl
  obtain ⟨i,hi,he⟩ := mem_image.mp min
  exact nm (by rw [show σ.symm m = i by rw [← he,σ.symm_apply_apply]];exact (inZ _).mp hi)

omit [Fintype I] [Fintype G] in
theorem Advance.crossed_pair (more : Advance v O A) (U : PaidThree v C {p,t,m} O)
    (eq : A i = {a,s}) (ha : a ∈ O e) (hs : s ∈ O t) (et : e ≠ t) :
    value v i (O i) < value v i {a,s} := by
  rw [← eq]
  refine (more i).resolve_left ?_
  intro same
  have pa := U.unique e i a ha (by rw [← same,eq];simp)
  have ts := U.unique t i s hs (by rw [← same,eq];simp)
  exact et (pa.trans ts.symm)

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

/-- At most one old alternate can still be disputed with these two
active pairs. No sourcehood of m or extra genericity is required. -/
theorem one_vacancy (D : Pose v O p t m {a,s} {h,r} A σ) (ha : a ∈ O p)
    (_rs : r ≠ s) (hr : r ∈ O t) (hs : s ∈ O t)
    (away : ∀ i q, q ∈ O t → value v i (O i) < value v i (insert g ((O t).erase q)) →
      ¬ Walk (Arrow v O) m i)
    (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i)) :
    Whole v O (insert g ((O t).erase r)) ∨ Whole v O (insert g ((O t).erase s)) := by
  obtain ⟨pt,_,tm⟩ := distinct L.paid
  rcases D.vacant_reachable L.paid with mp|mm
  · right
    have left := D.more.crossed_pair L.paid (D.left (σ.apply_symm_apply p)) ha hs pt
    have cap := L.highest.best (σ.symm p) a ((L.paid.active p (by simp)).2 ha)
    have high := left.trans_le (major_pair L.trial.nn (L.not_top hs) cap)
    exact fun i => le_of_not_gt (fun bid =>
      L.no_m_cross mixed hs bid (away i s hs bid) mp high)
  left
  have hh : h ∈ O m := by rw [L.topPair];simp
  have high := D.more.crossed_pair L.paid (D.right L.paid (σ.apply_symm_apply m)) hh hr tm.symm
  exact fun i => le_of_not_gt (fun bid =>
    L.no_m_cross mixed hr bid (away i r hr bid) mm high)

end TwoLow
#print axioms TwoLow.one_vacancy
end
end EFXNPlusFive.CommonTopMenu
