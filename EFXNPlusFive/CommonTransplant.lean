import EFXNPlusFive.CommonPaste

/-! # The two-alternate transplant [1013]

No genericity on the prices of the bare goods and no postulated
parallel classes are needed. The island is selected in the first
physical placement. Its old door supplies the whole M guard; both
candidate triples are checked at the resulting actual prices.
-/
namespace EFXNPlusFive.CommonTopMenu
open Finset CommonTopRepair CommonJoint Quartet
noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
  {v : I → G → ℝ} {O A : I → Finset G} {C P H E : Finset G} {rank : I → ℕ}
  {h u g a q r s : G} {p t m i j e k : I} {σ τ : Equiv.Perm I}
  {δ ε : I} {B : I → Finset G} {z l : G}

namespace TwoLow
variable (L : TwoLow v C rank O p t m h u g)
include L

theorem transplant_one (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (out : ¬ Home v O t m) (ha : a ∈ O p) (hz : z ∈ O t) (hl : l ∈ O t)
    (D : Pose v O p t m P H B σ) (ord : Order p m (σ δ) (σ ε))
    (first : value v δ (O δ) ≤ value v δ {h,l})
    (second : value v ε (O ε) ≤ value v ε {h,z})
    (cap : ∀ i, value v i {a,l} ≤ value v i (B δ))
    (lbid : ∃ i, Home v O m i ∧ value v i (O i) < value v i (insert g ((O t).erase l)))
    (oldM : Whole v B {h,u}) (oldZ : Whole v B (insert g ((O t).erase z)))
    (T : Pose v O p t m {a,l} (O m) A τ) (newL : Whole v A (insert g ((O t).erase l))) :
    ∃ V ρ, Pose v O p t m P H V ρ ∧ Whole v V {h,u} ∧
      Whole v V (insert g ((O t).erase z)) ∧ Whole v V (insert g ((O t).erase l)) ∧
      (∀ Q, Whole v B Q → Whole v A Q → Whole v V Q) := by
  obtain ⟨K,X,S⟩ := L.split_island D ord out
  obtain ⟨k,mk,bid⟩ := lbid
  obtain ⟨claimants,supporters⟩ :=
    L.island_confine mixed D ord S hl first ⟨k,bid⟩
  have kk := claimants k bid
  have strict (i : I) (eq : τ i = p) : value v i (O i) < value v i {a,l} :=
    T.more.crossed_pair L.paid (T.left eq) ha hl (distinct L.paid).1
  have here : τ.symm p ∈ K := by
    have lead := τ.apply_symm_apply p
    have outside : ¬ Home v O t (τ.symm p) := by
      intro ti
      have tp : Home v O t p := (show τ.symm p = p from (T.frozen _ ti).symm.trans lead) ▸ ti
      exact (distinct L.paid).1.symm (L.psource.no_entry tp)
    exact supporters _ outside ((strict _ lead).le.trans (major_pair L.trial.nn
      (L.not_top hl) (L.highest.best _ a ((L.paid.active p (by simp)).2 ha))))
  obtain ⟨V,ρ,state,inside,outside⟩ := S.splice D ord T here strict cap
  refine ⟨V,ρ,state,?_,?_,?_,?_⟩
  · intro i
    by_cases ik : i ∈ K
    · exact (S.in_cone L D ord kk mk i ik).2.trans (state.rise i)
    exact (oldM i).trans (outside i ik)
  · intro i
    by_cases ik : i ∈ K
    · have low : value v i (insert g ((O t).erase z)) ≤ value v i (O i) :=
        le_of_not_gt (fun high => L.island_cross mixed D ord S hz ik S.second
          (.inl ⟨high.le,second⟩))
      exact low.trans (state.rise i)
    exact (oldZ i).trans (outside i ik)
  · intro i
    by_cases ik : i ∈ K
    · exact (newL i).trans (inside i ik)
    exact (le_of_not_gt (fun high => ik (claimants i high))).trans (state.rise i)
  intro Q old new i
  by_cases ik : i ∈ K
  · exact (new i).trans (inside i ik)
  exact (old i).trans (outside i ik)

/-- The two actual slot orders. The hypothesis of an old z bid
is unnecessary: the z pair at its current holder already forces all
inside z comparisons. We keep it here to match the two-bid interface. -/
theorem transplant (mixed : ∀ i z, z ∈ O p → value v i {z,u} ≤ value v i (O i))
    (out : ¬ Home v O t m) (ha : a ∈ O p) (_hzl : z ≠ l) (hz : z ∈ O t) (hl : l ∈ O t)
    (swap : (r = z ∧ s = l) ∨ (r = l ∧ s = z))
    (D : Pose v O p t m {a,s} {h,r} B σ)
    (_zbid : ∃ i, value v i (O i) < value v i (insert g ((O t).erase z)))
    (lbid : ∃ i, Home v O m i ∧ value v i (O i) < value v i (insert g ((O t).erase l)))
    (oldM : Whole v B {h,u}) (oldZ : Whole v B (insert g ((O t).erase z)))
    (T : Pose v O p t m {a,l} (O m) A τ) (newL : Whole v A (insert g ((O t).erase l))) :
    ∃ V ρ, Pose v O p t m {a,s} {h,r} V ρ ∧ Whole v V {h,u} ∧
      Whole v V (insert g ((O t).erase z)) ∧ Whole v V (insert g ((O t).erase l)) ∧
      (∀ Q, Whole v B Q → Whole v A Q → Whole v V Q) := by
  have left := D.left (σ.apply_symm_apply p)
  have right := D.right L.paid (σ.apply_symm_apply m)
  have o : Order p m (σ (σ.symm p)) (σ (σ.symm m)) :=
    Or.inl ⟨σ.apply_symm_apply _,σ.apply_symm_apply _⟩
  have lower := D.rise (σ.symm p)
  have upper := D.rise (σ.symm m)
  rw [left] at lower
  rw [right] at upper
  have own (i : I) := L.highest.best i a ((L.paid.active p (by simp)).2 ha)
  rcases swap with ⟨rz,sl⟩|⟨rl,sz⟩
  · subst r s
    exact L.transplant_one mixed out ha hz hl D o
      (lower.trans (major_pair L.trial.nn (L.not_top hl) (own _))) upper
      (by intro i;rw [left]) lbid oldM oldZ T newL
  subst r s
  exact L.transplant_one mixed out ha hz hl D o.flip upper
    (lower.trans (major_pair L.trial.nn (L.not_top hz) (own _)))
    (by intro i;rw [right];exact major_pair L.trial.nn (L.not_top hl) (own i))
    lbid oldM oldZ T newL

end TwoLow
#print axioms TwoLow.transplant
end
end EFXNPlusFive.CommonTopMenu
